import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerFaces
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerFamily
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerStart

/-!
# The normal form of a dual graph with a loop round a vertex

A dual graph to which a small loop round a vertex is added has at all small heights the normal
form which the operator of loops gives to the coloured graph: in the band of an edge the strands
are parallel and in a polygon the loop cuts off the corners at the vertex.  This holds for every
start of the loop, except in the polygon in which it starts.

## Main results

* `BordismPresentation.StringNets.exists_cornerNormal`: the bands and polygons with the loop.
* `BordismPresentation.StringNets.exists_isNormalAt_loopAt`: the normal form with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u}

/-- The legs at a height of a family of exits with corners, listed as sides with corners. -/
theorem exitLegs_cornerExits (o : _root_.StringNet.Orientation M) (X : E → C) (A : C) (p : V)
    {n : ℕ} (col : Fin n → C) (s g e : D → RimExit n) (η : ℝ) (f : F)
    (hs : ∀ d, (col (s d).germ.1, (s d).germ.2) = (A, false))
    (hg : ∀ d, (col (g d).germ.1, (g d).germ.2) = dartLeg o X d)
    (he : ∀ d, (col (e d).germ.1, (e d).germ.2) = (A, true)) :
    exitLegs base col (cornerExits (M := M) p s g e) η f =
      cornerLegs A (dartLeg o X) (fun d => startsAt (M := M) p ((M.rot⁻¹ * M.flip) d))
        (fun d => exitPoint base η d (g d)) (fun d => exitPoint base η d (e d))
        (fun d => exitPoint base η ((M.rot⁻¹ * M.flip) d) (s ((M.rot⁻¹ * M.flip) d)))
        (List.iterate (M.rot⁻¹ * M.flip) (base.1 f)
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) - 1))
        ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 f) - 1]
          (base.1 f)) := by
  set nx : D → D := ⇑(M.rot⁻¹ * M.flip) with hnx
  set b := base.1 f
  set m := Function.minimalPeriod nx b - 1 with hm
  set U : D → List (Leg C) := fun d =>
    bif startsAt (M := M) p d then [⟨exitPoint base η d (s d), (A, false)⟩] else []
  set T : D → List (Leg C) := fun d =>
    bif startsAt (M := M) p (nx d) then [⟨exitPoint base η d (e d), (A, true)⟩] else []
  set Y : D → List (Leg C) := fun d => [⟨exitPoint base η d (g d), dartLeg o X d⟩]
  have hb : nx (nx^[m] b) = b := by
    rw [← Function.iterate_succ_apply' nx, Nat.succ_eq_add_one, hm, Nat.sub_add_cancel
      (_root_.StringNet.walk_period_pos M b)]
    exact Function.iterate_minimalPeriod
  have hblock : ∀ d, (cornerExits (M := M) p s g e d).map (fun c => (⟨exitPoint base η d c,
      (col c.germ.1, c.germ.2)⟩ : Leg C)) = U d ++ (Y d ++ T d) := fun d => by
    simp only [cornerExits, U, T, Y, ← hnx]
    cases startsAt (M := M) p d <;> cases startsAt (M := M) p (nx d) <;> simp [hs, hg, he]
  have hrow : ∀ d, ((⟨exitPoint base η d (g d), dartLeg o X d⟩ : Leg C) ::
      bif startsAt (M := M) p (nx d) then [⟨exitPoint base η d (e d), (A, true)⟩,
        ⟨exitPoint base η (nx d) (s (nx d)), (A, false)⟩] else []) =
        Y d ++ (T d ++ U (nx d)) := fun d => by
    cases h : startsAt (M := M) p (nx d) <;> simp [Y, T, U, h]
  rw [exitLegs, walk_eq_concat, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hblock, cornerRow, hrow]
  change (List.iterate nx b m).flatMap (fun d => U d ++ (Y d ++ T d)) ++
      (U (nx^[m] b) ++ (Y (nx^[m] b) ++ T (nx^[m] b))) =
    U (nx (nx^[m] b)) ++ (((List.iterate nx b m).flatMap fun d => Y d ++ (T d ++ U (nx d))) ++
      Y (nx^[m] b) ++ T (nx^[m] b))
  rw [hb, ← List.append_assoc (U b), ← List.append_assoc (U b),
    flatMap_corner_eq (ι := Leg C) nx U T Y m b]
  simp only [List.append_assoc]

variable {k : Type w} [Field k] [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The bands and polygons of a dual graph with a loop round a vertex** at small heights.  The
loop may start anywhere on its circle; only the polygon in which it starts is left out. -/
theorem exists_cornerNormal (hC : IsUnitCentral C) {X : E → C}
    {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f} {U U' : Set S}
    {G : ColouredGraph C σ U} {vf : F ≃ Fin G.numVertices} {ve : E ≃ Fin G.numEdges}
    {pl tm ln : D → ℝ} {dr : D → ℂ} (H : IsExitFamily Δ o G.toGraphData vf ve pl tm ln dr)
    (hcol : ∀ e, G.colour (ve e) = X e)
    (hhe : ∀ f, G.halfEdges (vf f) =
        (_root_.StringNet.walk M (base.1 f)).map (fun d => (ve (M.edge d), o.1 d)) ∧
      ∃ h : lineObj (G.ends (vf f)) = _root_.StringNet.boundaryWord M o base.1 X f,
        G.vertexColour (vf f) ≫ eqToHom h = ψ f)
    {p : V} {h : ℂ → S} {time place span : D → ℝ} {arc : D → ℝ → ℂ}
    (Hc : IsCornerLoop Δ p h time place span arc) (hdis : Disjoint G.support (h '' unitSquare))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {A : C} {L : ColouredGraph C σ U'}
    (hL : L.toGraphData = loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A) :
    ∃ (s g e : D → RimExit (G.numEdges + 1)) (η₀ : ℝ),
      IsRimFamily Δ (loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A)
        (cornerExits (M := M) p s g e) η₀ ∧
      (∀ d, (s d).germ = (Fin.last _, false) ∧
        (g d).germ = ((ve (M.edge d)).castSucc, o.1 d) ∧ (e d).germ = (Fin.last _, true)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IsCornerHeight Δ p time span arc t₀
          (loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A) s g e η ∧
        (∀ d, o.1 d = true →
          IsBandValue (loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A) (bandDisc Δ η d)
            (oppositeLine (crossLine o p A X (M.edge d))) (crossLine o p A X (M.edge d))
            (linePairing.cup (oppositeLine (crossLine o p A X (M.edge d))))) ∧
        ∀ f, shiftPath (h ∘ rim) t₀ 0 ∉ Δ.cell f '' openUnitSquare →
          IsFaceValue (loopData G.toGraphData (shiftPath (h ∘ rim) t₀) A) (faceDisc Δ η f) _
            (cornerValue o base.1 p A X f (ψ f)) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨D₂, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  set γ := shiftPath (h ∘ rim) t₀ with hγ
  let G₂ : ColouredGraph C σ U' :=
    ⟨loopData G.toGraphData γ A, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  obtain ⟨s, g, e, η₀, hK, hgerm, hev⟩ := exists_cornerFamily H Hc hdis ht₀ A
  refine ⟨s, g, e, η₀, hK, hgerm, ?_⟩
  have hs : ∀ d, (G₂.colour (s d).germ.1, (s d).germ.2) = (A, false) := fun d => by
    rw [(hgerm d).1]; simp [G₂]
  have hg : ∀ d, (G₂.colour (g d).germ.1, (g d).germ.2) = dartLeg o X d := fun d => by
    rw [(hgerm d).2.1]; simp [G₂, hcol]
  have he : ∀ d, (G₂.colour (e d).germ.1, (e d).germ.2) = (A, true) := fun d => by
    rw [(hgerm d).2.2]; simp [G₂]
  have hT : ∀ d, o.1 d = true →
      (cornerExits (M := M) p s g e d).map (fun c => (G₂.colour c.germ.1, c.germ.2)) =
        crossLine o p A X (M.edge d) := fun d hd => by
    refine Eq.trans ?_ ((sideWord_crossLine o p A X d).symm.trans (if_pos hd))
    simp only [cornerExits, crossBlock, optLeg]
    cases startsAt (M := M) p d <;> cases startsAt (M := M) p ((M.rot⁻¹ * M.flip) d) <;>
      simp [hs, hg, he]
  have hband : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, o.1 d = true →
      IsBandValue G₂.toGraphData (bandDisc Δ η d) (oppositeLine (crossLine o p A X (M.edge d)))
        (crossLine o p A X (M.edge d))
        (linePairing.cup (oppositeLine (crossLine o p A X (M.edge d)))) :=
    eventually_all.2 fun d => by
      by_cases hd : o.1 d = true
      · have hne : cornerExits (M := M) p s g e d ≠ [] := by simp [cornerExits]
        have := IsRimFamily.eventually_isBandValue (G := G₂) hK d hne
        rw [hT d hd] at this
        exact this.mono fun η h _ => h
      · exact Eventually.of_forall fun η h => absurd h hd
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ c ∈ (cornerExits (M := M) p s g e d).toFinset,
      η / c.dir.im < c.len :=
    eventually_all.2 fun d => (Finset.eventually_all _).2 fun c hc =>
      nhdsWithin_le_nhds ((show Continuous fun η : ℝ => η / c.dir.im by fun_prop).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds (by
          simpa using (hK.exit d c (List.mem_toFinset.1 hc)).pos)))
  have hvert : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f, η ∈ Ioo (0 : ℝ) (1 / 4) ∧
      G.vertex (vf f) ∈ faceDisc Δ η f '' unitSquare := eventually_all.2 fun f => by
    obtain ⟨z, hz, hze⟩ := H.vertex_mem f
    exact (eventually_inner Δ f isCompact_singleton (singleton_subset_iff.2 hz)).mono
      fun η hη => ⟨hη.1, image_mono openUnitSquare_subset (hη.2.1 ⟨z, rfl, hze⟩)⟩
  filter_upwards [hband, hsmall, hvert, IsRimFamily.eventually_hasLegs (G := G₂) hK, hev]
    with η hb hlen hv hlegs hin
  refine ⟨hin, hb, fun f hstart => ?_⟩
  obtain ⟨hrim, hL, hval⟩ := hlegs f
  obtain ⟨hη4, hvf⟩ := hv f
  set W := _root_.StringNet.walk M (base.1 f)
  have hW : ∀ d ∈ W, M.face d = f := fun d hd => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    exact face_side f j
  have htime : ∀ {d : D} {c}, c ∈ cornerExits (M := M) p s g e d →
      c.time - η / c.dir.im ∈ Icc (0 : ℝ) 1 := fun {d c} hc => by
    have h1 := hK.exit d c hc
    exact ⟨by linarith [hlen d c (List.mem_toFinset.2 hc), h1.le_time],
      by linarith [h1.time_le, div_pos hη4.1 h1.im_pos]⟩
  -- the shrunk polygon is inside the polygon
  have hoff : faceDisc Δ η f '' unitSquare ⊆ Δ.cell f '' openUnitSquare := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, homothety_mem_openUnitSquare ⟨by linarith [hη4.2], by linarith [hη4.1]⟩ hz, rfl⟩
  have hleg := exitLegs_cornerExits (base := base) o X A p G₂.colour s g e η f hs hg he
  rw [hleg] at hrim hL
  refine isFaceValue_cornerValue hC G₂
    ((isEmbeddedDisc_faceDisc Δ hη4 f).mono (subset_univ _)) o base.1 p A X f
    (v := (vf f).castSucc) (by simpa [G₂] using hvf) ?_ ?_
    (fun d => ((ve (M.edge d)).castSucc, o.1 d)) _ _ _ ?_ ?_ ?_ ?_ ?_ hL hrim
  · refine Fin.lastCases (fun hw => ?_) fun w hw => ?_
    · exact absurd (hoff (by simpa [G₂] using hw)) hstart
    · obtain ⟨z, hz, hze⟩ := hoff (show G.vertex w ∈ _ by simpa [G₂] using hw)
      obtain ⟨a, ha, hae⟩ := H.vertex_mem (vf.symm w)
      rw [Equiv.apply_symm_apply] at hae
      by_contra hne
      exact Δ.cell_disjoint _ _ (fun e => hne (by rw [← e, Equiv.apply_symm_apply])) a ha z hz
        (hae.trans hze.symm)
  · refine Fin.lastCases (fun hw => ?_) fun i hw => ?_
    · exact hstart (hoff (hw ⟨0, left_mem_Icc.2 zero_le_one, by simp [G₂]⟩))
    · obtain ⟨d, hd⟩ := M.edge_surjective (ve.symm i)
      have h1 := H.exit d
      have hτ : tm d ∈ Icc (0 : ℝ) 1 := ⟨h1.pos.le.trans h1.le_time, h1.time_lt.le⟩
      obtain ⟨z, hz, hze⟩ := hoff (hw ⟨cond (o.1 d) (tm d) (1 - tm d), by
        cases o.1 d <;> simp [hτ.1, hτ.2], rfl⟩)
      have h2 : G₂.edge i.castSucc (cond (o.1 d) (tm d) (1 - tm d)) ∈ Δ.skeleton := by
        simpa [G₂, GraphData.germ, hd] using (h1.mem_skeleton_iff _ hτ).2 rfl
      exact Δ.cell_notMem f z hz (hze ▸ h2)
  · simp [G₂, (hhe f).1, Function.comp_def]
  · simp [G₂, GraphData.ends, (hhe f).1, Function.comp_def, hcol]
  · obtain ⟨hl, hψ⟩ := (hhe f).2
    rw [← hψ]
    refine HEq.trans ?_ (comp_eqToHom_heq _ _).symm
    simp [G₂]
  · intro d hd
    have hc : g d ∈ cornerExits (M := M) p s g e d := mem_cornerExits.2 (.inr (.inl rfl))
    have hin' := hin.germ_subset d
    rw [hW d hd, (hgerm d).2.1] at hin'
    refine ⟨_, htime hc, ?_, hin'⟩
    rw [hval d (hW d hd) _ hc, (hgerm d).2.1]
  · intro d hd hp
    have hd' := (_root_.StringNet.vert_flip_eq_vert_next M d).trans hp
    have hfn : M.face ((M.rot⁻¹ * M.flip) d) = f := by
      have := Fintype.ofFinite D
      rw [← CombinatorialMapB.face_flip_rot M]
      simpa [M.flip_flip] using hW d hd
    obtain ⟨hlt, hsub⟩ := hin.arc_subset d _ rfl hp fun t ht e => hstart (by
      have h0 := (Hc.span_mem _ hp).1
      refine ⟨_, Hc.arc_mem _ hp (t / span ((M.rot⁻¹ * M.flip) d))
        ⟨div_pos ht.1 h0, (div_lt_one h0).2 ht.2⟩, ?_⟩
      rw [← hfn, Hc.cell_arc _ hp _ ⟨(div_pos ht.1 h0).le, ((div_lt_one h0).2 ht.2).le⟩,
        div_mul_cancel₀ _ h0.ne', e, hγ, shiftPath, zero_add, Int.fract_eq_self.2 ht₀,
        Function.comp_apply])
    rw [hW d hd] at hsub
    have hce : e d ∈ cornerExits (M := M) p s g e d := mem_cornerExits.2 (.inr (.inr ⟨hd', rfl⟩))
    have hcs : s ((M.rot⁻¹ * M.flip) d) ∈
        cornerExits (M := M) p s g e ((M.rot⁻¹ * M.flip) d) :=
      mem_cornerExits.2 (.inl ⟨hp, rfl⟩)
    obtain ⟨a, b⟩ := htime hcs
    refine ⟨_, _, ⟨by linarith, by linarith⟩, _, htime hce, hlt, ?_, ?_,
      hsub.trans inter_subset_left⟩
    · rw [hval _ hfn _ hcs, (hgerm _).1]
      simp [G₂, GraphData.germ]
    · rw [hval d (hW d hd) _ hce, (hgerm d).2.2, (hgerm _).1]
      simp [G₂, GraphData.germ]

/-- **The normal form of a loop round a vertex.**  Some graph with the class of the loop additions
at the vertex has at all small heights the normal form with the loop. -/
theorem exists_isNormalAt_loopAt (hC : IsUnitCentral C) {X : E → C}
    {ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 X f}
    {G : ColouredGraph C σ (range Δ.point)ᶜ} (hG : IsDualGraph Δ o X ψ G) (p : V) (A : C) :
    ∃ G₂ : ColouredGraph C σ (range Δ.point)ᶜ,
      (∀ G', IsLoopAround (Δ.point p) A G G' → netClass k σ (Finsupp.single G' 1) = netClass k σ
          (Finsupp.single G₂ 1)) ∧
        ∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G₂.toGraphData η
          (_root_.StringNet.loops k M o base.1 (_root_.StringNet.loopAt p A)
            (_root_.StringNet.mk k M o base.1 X ψ)) := by
  classical
  obtain ⟨vf, ve, pl, tm, ln, dr, H, hcol, hhe⟩ := exists_isExitFamily hG
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  obtain ⟨h, time, place, span, arc, Hc, hmaps⟩ := exists_isCornerLoop Δ p
    ((isClosed_support G).isOpen_compl.mem_nhds
      (notMem_support (U := (range Δ.point)ᶜ) (fun hm => hm ⟨p, rfl⟩) G))
  have hdis : Disjoint G.support (h '' unitSquare) :=
    disjoint_left.2 fun y hy ⟨z, hz, e⟩ => hmaps hz (e ▸ hy)
  obtain ⟨x₀, hx₀⟩ := M.vert_surjective p
  have hQ := finite_range Δ.point
  have hf := isLocalIn_netClass (k := k) (C := C) (σ := σ) (U := (range Δ.point)ᶜ)
  have ht₀ := Ioo_subset_Ico_self (Hc.time_mem_Ioo hx₀)
  obtain ⟨G₂, hL, hall⟩ := hf.exists_shiftedLoop hC hQ.isClosed.isOpen_compl hQ Subset.rfl
    ⟨p, rfl⟩ A ⟨Hc.disc, Hc.centre, Hc.inter_points, hdis⟩ ht₀
  refine ⟨G₂, fun G' h => (hf.eq_roundValue hC hQ Subset.rfl (by simp) h).trans hall, ?_⟩
  obtain ⟨_, _, _, _, -, -, hev⟩ := exists_cornerNormal hC H hcol hhe Hc hdis ht₀ hL
  have hstart : shiftPath (h ∘ rim) (time x₀) 0 ∈ Δ.skeleton := by
    have hray := Hc.ray x₀ hx₀ 1 ⟨zero_le_one, one_le_two⟩
    rw [mul_one, AffineMap.lineMap_apply_one] at hray
    rw [shiftPath, zero_add, Int.fract_eq_self.2 ht₀, Function.comp_apply, ← hray]
    obtain ⟨a, b⟩ := Hc.place_mem x₀ hx₀
    exact .inr (mem_iUnion.2 ⟨x₀, _, ⟨a.le, by linarith⟩, rfl⟩)
  filter_upwards [hev] with η hη
  rw [hL]
  exact ⟨crossLine o p A X, fun e => oppositeLine (crossLine o p A X e),
    fun e => linePairing.cup (oppositeLine (crossLine o p A X e)),
    fun f => cornerValue o base.1 p A X f (ψ f), hη.2.1,
    fun f => hη.2.2 f fun ⟨z, hz, hze⟩ => Δ.cell_notMem f z hz (hze ▸ hstart),
    loops_loopAt_mk_eq_sidesClass o base.1 k p A X ψ⟩

end BordismPresentation.StringNets
