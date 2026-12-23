import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowFrame
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# Local functions of windows

A function that is local off some points, of which a window sees at most its centre, takes one
value on two windows with the same values that agree outside the disc, and is bilinear in the two
values of a window.

## Main results

* `BordismPresentation.StringNets.IsWindow.eq`: windows with the same values.
* `BordismPresentation.StringNets.IsLocalIn.exists_windowForm`: the bilinear form of windows.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U Q : Set S} {h : ℂ → S}
  {a a' : C × Bool} {i r : C} {u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
  {w : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]}

omit [T2Space S] in
/-- A half turn of a disc is a disc with the same image. -/
theorem exists_halfTurnDisc (hd : IsEmbeddedDisc σ univ h) :
    IsEmbeddedDisc σ univ (fun z => h ⟨1 - z.re, 1 - z.im⟩) ∧
      (fun z : ℂ => h ⟨1 - z.re, 1 - z.im⟩) '' unitSquare = h '' unitSquare := by
  obtain ⟨E, hdet, happ, himg⟩ := exists_halfTurn
  have hh : (fun z : ℂ => h ⟨1 - z.re, 1 - z.im⟩) = h ∘ E := funext fun z => by simp [happ]
  have hE : E '' unitSquare = unitSquare := by simp [unitSquare, himg]
  rw [hh, image_comp, hE]
  exact ⟨isEmbeddedDisc_comp_affine hd (E : ℂ →ᵃ[ℝ] ℂ) hdet
    (mapsTo_iff_image_subset.2 hE.subset), rfl⟩

/-- In the band two windows trace each other. -/
theorem IsWindow.isTraced {u' : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
    {w' : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]} (hd : IsEmbeddedDisc σ univ h)
    (G G' : ColouredGraph C σ U) (hW : IsWindow G.toGraphData h a a' i r u w)
    (hW' : IsWindow G'.toGraphData h a a' i r u' w') {e : Fin G.numEdges} {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) (hst : s < t)
    (hin : ∀ x ∈ Icc s t, G.edge e x ∈ h '' unitSquare \ (h '' topBand ∪ h '' bottomBand)) :
    IsTraced G.toGraphData G'.toGraphData e s t := by
  have hM : middleBand ⊆ unitSquare :=
    (isPiece_box le_rfl le_rfl (by norm_num) (by norm_num)).subset
  have hpos : ∀ x ∈ Icc s t, ∃ z : ℂ, z ∈ bandSegments ∧ 7 / 16 < z.im ∧ z.im < 9 / 16 ∧
      z ∈ middleBand ∧ G.edge e x = h z := fun x hx => by
    obtain ⟨⟨z, hz, hze⟩, hzK⟩ := hin x hx
    have h1 : z.im < 9 / 16 := not_le.1 fun hle =>
      hzK (.inl ⟨z, ⟨hz.1, hle, hz.2.2⟩, hze⟩)
    have h2 : 7 / 16 < z.im := not_le.1 fun hle => hzK (.inr ⟨z, ⟨hz.1, hz.2.1, hle⟩, hze⟩)
    have hzM : z ∈ middleBand := ⟨hz.1, h2.le, h1.le⟩
    obtain ⟨y, hy, hye⟩ := hW.band ⟨hze ▸ edge_mem_support G.toGraphData e
      (Icc_subset_Icc hs ht hx), z, hzM, hze⟩
    have hyq : y ∈ unitSquare :=
      union_subset ((isPiece_unitSquare.convex.segment_subset (by constructor <;> norm_num)
          (by constructor <;> norm_num)))
        (isPiece_unitSquare.convex.segment_subset (by constructor <;> norm_num)
          (by constructor <;> norm_num)) hy
    obtain rfl := hd.injOn hyq hz (hye.trans hze.symm)
    exact ⟨y, hy, h2, h1, hzM, hze.symm⟩
  have hsupp : h '' bandSegments ⊆ G'.support := by
    have key : ∀ {p q : ℂ} {X : C}, IsRun G'.toGraphData h p q X → p ∈ unitSquare → q ∈ unitSquare →
        h '' segment ℝ p q ⊆ G'.support := fun hr hp hq =>
      hr.image_segment_subset hd G' (isPiece_unitSquare.convex.segment_subset hp hq)
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz <;> obtain ⟨l, ⟨h0, h1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
      rcases le_total l (1 / 2) with hl | hl
    · exact key hW'.leftRun.2 (by constructor <;> norm_num) (by constructor <;> norm_num)
        (mem_image_of_mem h (mem_segment_iff_exists.2 ⟨1 - 2 * l, ⟨by linarith, by linarith⟩,
          by apply Complex.ext <;> simp <;> ring⟩))
    · exact key hW'.leftRun.1 (by constructor <;> norm_num) (by constructor <;> norm_num)
        (mem_image_of_mem h (mem_segment_iff_exists.2 ⟨2 - 2 * l, ⟨by linarith, by linarith⟩,
          by apply Complex.ext <;> simp <;> ring⟩))
    · exact key hW'.rightRun.1 (by constructor <;> norm_num) (by constructor <;> norm_num)
        (mem_image_of_mem h (mem_segment_iff_exists.2 ⟨2 * l, ⟨by linarith, by linarith⟩,
          by apply Complex.ext <;> simp <;> ring⟩))
    · exact key hW'.rightRun.2 (by constructor <;> norm_num) (by constructor <;> norm_num)
        (mem_image_of_mem h (mem_segment_iff_exists.2 ⟨2 * l - 1, ⟨by linarith, by linarith⟩,
          by apply Complex.ext <;> simp <;> ring⟩))
  refine isTraced_of_isRun G G' hs ht hst (fun x hx => ?_) ?_ (h := h)
  · obtain ⟨z, hz, -, -, hzM, e1⟩ := hpos x hx
    rw [e1]
    exact ⟨hsupp (mem_image_of_mem h hz),
      fun hv => disjoint_left.1 hW.disjoint_band hv (mem_image_of_mem h hzM),
      fun hv => disjoint_left.1 hW'.disjoint_band hv (mem_image_of_mem h hzM)⟩
  have hIoo : ∀ x ∈ Icc s t, x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    obtain ⟨z, -, -, -, hzM, e1⟩ := hpos x hx
    refine mem_Ioo_of_edge_eq G (e := e) (Icc_subset_Icc hs ht hx) rfl fun v hv => ?_
    exact disjoint_left.1 hW.disjoint_band ⟨v, hv.trans e1⟩ (mem_image_of_mem h hzM)
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ Ioo s t,
      G.edge e x ∉ ({h ⟨3 / 8, 1 / 2⟩, h ⟨5 / 8, 1 / 2⟩} : Set S) := by
    by_contra hno
    push Not at hno
    exact Ioo_infinite hst (Finite.of_finite_image
      (((finite_singleton _).insert _).subset (image_subset_iff.2 hno))
      ((G.edge_injOn e).mono fun x hx => hIoo x (Ioo_subset_Icc_self hx)))
  obtain ⟨z, hz, h2, h1, -, e1⟩ := hpos x (Ioo_subset_Icc_self hx)
  rw [e1] at hxn
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxn
  refine ⟨x, hx, ?_⟩
  rcases hz with hz | hz <;> obtain ⟨l, hl, rfl⟩ := mem_segment_iff_exists.1 hz <;>
    have hl' : l ≠ 1 / 2 := by
      rintro rfl
      first
        | (refine hxn.1 (congrArg h ?_); apply Complex.ext <;> norm_num; done)
        | (refine hxn.2 (congrArg h ?_); apply Complex.ext <;> norm_num)
  all_goals
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    rcases lt_or_gt_of_ne hl' with hl₁ | hl₁
  · exact ⟨_, _, i, hW.leftRun.2, hW'.leftRun.2, 1 - 2 * l, ⟨by linarith, by linarith⟩,
      e1.trans (congrArg h (by apply Complex.ext <;> simp <;> ring))⟩
  · exact ⟨_, _, i, hW.leftRun.1, hW'.leftRun.1, 2 - 2 * l, ⟨by linarith, by linarith⟩,
      e1.trans (congrArg h (by apply Complex.ext <;> simp <;> ring))⟩
  · exact ⟨_, _, r, hW.rightRun.1, hW'.rightRun.1, 2 * l, ⟨by linarith, by linarith⟩,
      e1.trans (congrArg h (by apply Complex.ext <;> simp <;> ring))⟩
  · exact ⟨_, _, r, hW.rightRun.2, hW'.rightRun.2, 2 * l - 1, ⟨by linarith, by linarith⟩,
      e1.trans (congrArg h (by apply Complex.ext <;> simp <;> ring))⟩

/-- **Two windows that agree outside the disc agree outside the two rectangles**. -/
theorem IsWindow.agreeOutside_bands {u' : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]}
    {w' : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]} (hd : IsEmbeddedDisc σ univ h)
    (G G' : ColouredGraph C σ U) (hW : IsWindow G.toGraphData h a a' i r u w)
    (hW' : IsWindow G'.toGraphData h a a' i r u' w')
    (hag : G.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    G.AgreeOutside G'.toGraphData (h '' topBand ∪ h '' bottomBand) := by
  have hv : ∀ (H : GraphData C S), Disjoint (range H.vertex) (h '' middleBand) →
      range H.vertex ∩ h '' unitSquare ⊆ h '' topBand ∪ h '' bottomBand := by
    rintro H hH x ⟨hx, z, hz, rfl⟩
    rcases le_total (9 / 16) z.im with h1 | h1
    · exact .inl (mem_image_of_mem h ⟨hz.1, h1, hz.2.2⟩)
    rcases le_total z.im (7 / 16) with h2 | h2
    · exact .inr (mem_image_of_mem h ⟨hz.1, hz.2.1, h2⟩)
    · exact (disjoint_left.1 hH hx (mem_image_of_mem h ⟨hz.1, h2, h1⟩)).elim
  exact agreeOutside_of_piece G G' hd isPiece_unitSquare (hW.hasLegs hd G) (hW'.hasLegs hd G')
    hag subset_union_right (hv _ hW.disjoint_band) (hv _ hW'.disjoint_band)
    (fun _ _ _ hs ht hst hin => hW.isTraced hd G G' hW' hs ht hst hin)
    fun _ _ _ hs ht hst hin => hW'.isTraced hd G' G hW hs ht hst hin

/-- **The value above replaced**: windows with every value above. -/
theorem IsWindow.exists_top (hQU : Qᶜ ⊆ U) (hd : IsEmbeddedDisc σ univ h)
    (hhQ : h '' unitSquare ∩ Q ⊆ {h squareCentre}) (G : ColouredGraph C σ U)
    (hW : IsWindow G.toGraphData h a a' i r u w)
    (u' : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]) :
    ∃ G' : ColouredGraph C σ U, G.AgreeOutside G'.toGraphData (h '' topBand) ∧
      IsWindow G'.toGraphData h a a' i r u' w := by
  obtain ⟨E, hdet, -, himg, hdE⟩ := exists_boxChart hd hhQ (a₁ := 0) (a₂ := 1) (b₁ := 9 / 16)
    (b₂ := 1) one_pos (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
    fun hc => absurd hc.2.1 (by norm_num [squareCentre])
  replace himg : E '' unitSquare = topBand := himg
  have hv := (hasValue_comp_affine_iff E hdet).2 (himg ▸ hW.top)
  obtain ⟨G', v, hag, hv', -⟩ := exists_starReplace G (hdE.mono hQU) hv
    (interior_unitSquare ▸ squareCentre_mem_interior) (u' ≫ castLine (map_colour_moveLeg E.symm
      (topLegs a i r)).symm)
  have himg' : (h ∘ E) '' unitSquare = h '' topBand := by rw [image_comp, himg]
  rw [himg'] at hag
  exact ⟨G', hag, hW.of_top hd hag (himg ▸ (hasValue_comp_affine_iff E hdet).1 hv')⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {M : Type*} [AddCommGroup M]
  [Module k M] {f : ColouredGraph C σ U → M}

/-- **A local function takes one value on windows** with the same values that agree outside the
disc. -/
theorem IsWindow.eq (hf : IsLocalIn k Qᶜ f) (hQU : Qᶜ ⊆ U) (hd : IsEmbeddedDisc σ univ h)
    (hhQ : h '' unitSquare ∩ Q ⊆ {h squareCentre}) {G G' : ColouredGraph C σ U}
    (hW : IsWindow G.toGraphData h a a' i r u w) (hW' : IsWindow G'.toGraphData h a a' i r u w)
    (hag : G.AgreeOutside G'.toGraphData (h '' unitSquare)) : f G = f G' := by
  obtain ⟨E, hdet, -, himg, hdE⟩ := exists_boxChart hd hhQ (a₁ := 0) (a₂ := 1) (b₁ := 9 / 16)
    (b₂ := 1) one_pos (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
    fun hc => absurd hc.2.1 (by norm_num [squareCentre])
  replace himg : E '' unitSquare = topBand := himg
  obtain ⟨F, fdet, -, fimg, hdF⟩ := exists_boxChart hd hhQ (a₁ := 0) (a₂ := 1) (b₁ := 0)
    (b₂ := 7 / 16) one_pos (by norm_num) le_rfl le_rfl le_rfl (by norm_num)
    fun hc => absurd hc.2.2 (by norm_num [squareCentre])
  replace fimg : F '' unitSquare = bottomBand := fimg
  set K := h '' topBand ∪ h '' bottomBand with hK
  have hag₁ := hW.agreeOutside_bands hd G G' hW' hag
  have himgF : (h ∘ F) '' unitSquare = h '' bottomBand := by rw [image_comp, fimg]
  set z := squareCentre
  have hz : z ∈ interior unitSquare := squareCentre_mem_interior
  -- both below by one star
  have step : ∀ H : ColouredGraph C σ U, IsWindow H.toGraphData h a a' i r u w →
      ∃ H₁ : ColouredGraph C σ U, H.AgreeOutside H₁.toGraphData (h '' bottomBand) ∧
        f H = f H₁ ∧ HasValue H₁.toGraphData h topBand (topLegs a i r) u ∧
        ∃ (v : Fin H₁.numVertices) (he : H₁.ends v =
            ((bottomLegs a' i r).map (moveLeg F.symm)).map Leg.colour),
          H₁.vertexColour v ≫ castLine he =
              w ≫ castLine (map_colour_moveLeg F.symm (bottomLegs a' i r)).symm ∧
          H₁.IsStar (h ∘ F) unitSquare v z
            (((bottomLegs a' i r).map (moveLeg F.symm)).map Leg.point) := by
    intro H hH
    have hv := (hasValue_comp_affine_iff F fdet).2 (fimg ▸ hH.bottom)
    obtain ⟨H₁, v, E', hR, ha, hs⟩ := exists_replacement H (hdF.mono hQU) isPiece_unitSquare
      (hasLegs_of_hasValue H hdF hv isPiece_unitSquare) hz
      (w ≫ castLine (map_colour_moveLeg F.symm (bottomLegs a' i r)).symm)
    obtain ⟨he, hc⟩ := hR.colour_new
    have hv₁ := HasValue.vertex (G := H₁.toGraphData) (h := h ∘ F) v z he hs
    rw [hc] at hv₁
    have hcl := isClosed_image_piece hd (isPiece_box (a₁ := 0) (a₂ := 1) (b₁ := 0)
      (b₂ := 7 / 16) le_rfl le_rfl le_rfl (by norm_num))
    refine ⟨H₁, himgF ▸ ha, hf.eq_of_hasValue hdF hv hv₁ ha,
      hasValue_of_agreeOutside hcl (himgF ▸ ha) hH.top
        (isPiece_box le_rfl le_rfl (by norm_num) le_rfl) (disjoint_left.2 ?_), v, he, hc, hs⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rw [hd.injOn ⟨hy.1, hy.2.1, hy.2.2.trans (by norm_num)⟩
      ⟨hx.1, (by norm_num : (0 : ℝ) ≤ 9 / 16).trans hx.2.1, hx.2.2⟩ hyx] at hy
    linarith [hy.2.2, hx.2.1]
  obtain ⟨H, haH, hcH, htH, v, he, hcol, hs⟩ := step G hW
  obtain ⟨H', haH', hcH', htH', v', he', hcol', hs'⟩ := step G' hW'
  have hag₂ : H.AgreeOutside H'.toGraphData K :=
    AgreeOutside.trans (AgreeOutside.trans (agreeOutside_mono subset_union_right ⟨haH.2, haH.1⟩)
      hag₁) (agreeOutside_mono subset_union_right haH')
  have hmF : (h ∘ F) z ∈ (h ∘ F) '' unitSquare := mem_image_of_mem _ (interior_subset hz)
  set L := (bottomLegs a' i r).map (moveLeg F.symm) with hL
  have hv₁ := HasValue.vertex (G := H.toGraphData) (h := h ∘ F) v z he hs
  have hv₁' := HasValue.vertex (G := H'.toGraphData) (h := h ∘ F) v' z he' hs'
  have HL := hasLegs_of_hasValue H hdF hv₁ isPiece_unitSquare
  have hcommon : ∀ {A B : ColouredGraph C σ U} {x : Fin A.numVertices} {y : Fin B.numVertices},
      A.ends x = L.map Leg.colour → B.ends y = L.map Leg.colour →
      A.IsStar (h ∘ F) unitSquare x z (L.map Leg.point) →
      B.IsStar (h ∘ F) unitSquare y z (L.map Leg.point) →
      ∀ e, ∀ s t : ℝ, 0 ≤ s → t ≤ 1 → s < t →
        (∀ l ∈ Icc s t, A.edge e l ∈
          (h ∘ F) '' unitSquare \ (h '' topBand ∪ {(h ∘ F) z})) →
        IsTraced A.toGraphData B.toGraphData e s t := by
    intro A B x y hx hy hsx hsy e s t hs ht hst hin
    refine isTraced_of_isStar A B hdF isPiece_unitSquare hsx hsy HL.nodup
      (K' := h '' topBand ∪ {(h ∘ F) z}) (.inr rfl) (fun j p q hp hq _ => ?_) hs ht hst hin
    have hj : j < (B.halfEdges y).length := by
      rw [← hsy.2.2.1]
      exact (List.getElem?_eq_some_iff.1 hq).1
    refine ⟨j, _, List.getElem?_eq_getElem hj, hq, ?_⟩
    have h1 := congrArg (·[j]?) (hx.trans hy.symm)
    simp only [GraphData.ends, List.getElem?_map, hp, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  have hag₃ : H.AgreeOutside H'.toGraphData (h '' topBand ∪ {(h ∘ F) z}) := by
    refine agreeOutside_of_piece H H' hdF isPiece_unitSquare HL
      (hasLegs_of_hasValue H' hdF hv₁' isPiece_unitSquare) hag₂ (himgF.symm ▸
        union_subset_union_left _ subset_union_left) ?_ ?_ (hcommon he he' hs hs')
      (hcommon he' he hs' hs)
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      rw [hs.2.2.2.2.2.1 x hx, hs.2.2.2.1]
      exact .inr rfl
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      rw [hs'.2.2.2.2.2.1 x hx, hs'.2.2.2.1]
      exact .inr rfl
  have hag₄ : H.AgreeOutside H'.toGraphData (h '' topBand) :=
    agreeOutside_of_vertex H H' he he' (hcol.trans hcol'.symm) hs hs' hag₃
  rw [hcH, hcH']
  have himgE : (h ∘ E) '' unitSquare = h '' topBand := by rw [image_comp, himg]
  exact hf.eq_of_hasValue hdE ((hasValue_comp_affine_iff E hdet).2 (himg ▸ htH))
    ((hasValue_comp_affine_iff E hdet).2 (himg ▸ htH')) (himgE ▸ hag₄)

/-- **Values above that cancel give windows that cancel.** -/
theorem IsWindow.sum_smul_eq_zero (hf : IsLocalIn k Qᶜ f) (hQU : Qᶜ ⊆ U)
    (hd : IsEmbeddedDisc σ univ h) (hhQ : h '' unitSquare ∩ Q ⊆ {h squareCentre})
    (G : ColouredGraph C σ U) {n : ℕ}
    (x : Fin n → k) (Γ : Fin n → ColouredGraph C σ U)
    (y : Fin n → (𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]))
    (hW : ∀ j, IsWindow (Γ j).toGraphData h a a' i r (y j) w)
    (hag : ∀ j, G.AgreeOutside (Γ j).toGraphData (h '' unitSquare))
    (h0 : ∑ j, x j • y j = 0) : ∑ j, x j • f (Γ j) = 0 := by
  rcases n with - | n
  · simp
  obtain ⟨E, hdet, -, himg, hdE⟩ := exists_boxChart hd hhQ (a₁ := 0) (a₂ := 1) (b₁ := 9 / 16)
    (b₂ := 1) one_pos (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
    fun hc => absurd hc.2.1 (by norm_num [squareCentre])
  replace himg : E '' unitSquare = topBand := himg
  have himgE : (h ∘ E) '' unitSquare = h '' topBand := by rw [image_comp, himg]
  choose Δ hΔ hΔW using fun j => (hW 0).exists_top hQU hd hhQ (Γ 0) (y j)
  have heq : ∀ j, f (Γ j) = f (Δ j) := fun j => (hW j).eq hf hQU hd hhQ (hΔW j)
    (AgreeOutside.trans ⟨(hag j).2, (hag j).1⟩ (AgreeOutside.trans (hag 0) (agreeOutside_mono
        (image_mono (isPiece_box le_rfl le_rfl (by norm_num) le_rfl).subset) (hΔ j))))
  simp only [heq]
  refine hf.sum_smul_eq_zero hdE x Δ
    (L := (topLegs a i r).map (moveLeg E.symm))
    (fun j => y j ≫ castLine (map_colour_moveLeg E.symm (topLegs a i r)).symm)
    (fun j => (hasValue_comp_affine_iff E hdet).2 (himg ▸ (hΔW j).top))
    (fun j l => himgE ▸ AgreeOutside.trans ⟨(hΔ j).2, (hΔ j).1⟩ (hΔ l)) ?_
  simp only [← Linear.smul_comp, ← Preadditive.sum_comp]
  rw [h0, Limits.zero_comp]

/-- **The bilinear form of windows**: the value of a local function at a window that agrees with a
graph outside the disc is a bilinear function of the two values of the window. -/
theorem IsLocalIn.exists_windowForm (hf : IsLocalIn k Qᶜ f) (hQU : Qᶜ ⊆ U)
    (hd : IsEmbeddedDisc σ univ h) (hhQ : h '' unitSquare ∩ Q ⊆ {h squareCentre})
    (G : ColouredGraph C σ U) (a a' : C × Bool) (i r : C) :
    ∃ B : (𝟙_ C ⟶ lineObj [(r, false), a, (i, true)]) →ₗ[k]
        (𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]) →ₗ[k] M,
      ∀ (Γ : ColouredGraph C σ U) u w, G.AgreeOutside Γ.toGraphData (h '' unitSquare) →
        IsWindow Γ.toGraphData h a a' i r u w → f Γ = B u w := by
  by_cases hex : ∃ (Γ : ColouredGraph C σ U) (u : 𝟙_ C ⟶ lineObj [(r, false), a, (i, true)])
      (w : 𝟙_ C ⟶ lineObj [(i, false), a', (r, true)]),
      G.AgreeOutside Γ.toGraphData (h '' unitSquare) ∧ IsWindow Γ.toGraphData h a a' i r u w
  swap
  · exact ⟨0, fun Γ u w h1 h2 => absurd ⟨Γ, u, w, h1, h2⟩ hex⟩
  obtain ⟨Γ₀, u₀, w₀, hag₀, hW₀⟩ := hex
  obtain ⟨hd', himg'⟩ := exists_halfTurnDisc hd
  set h' : ℂ → S := fun z => h ⟨1 - z.re, 1 - z.im⟩ with hh'
  have hc' : h' squareCentre = h squareCentre :=
    congrArg h (by apply Complex.ext <;> norm_num [squareCentre])
  have hhQ' : h' '' unitSquare ∩ Q ⊆ {h' squareCentre} := by rwa [himg', hc']
  have hback : (fun z : ℂ => h' ⟨1 - z.re, 1 - z.im⟩) = h := funext fun z => by simp [hh']
  have htop : topBand ⊆ unitSquare :=
    (isPiece_box le_rfl le_rfl (by norm_num) le_rfl).subset
  -- all windows
  have hall : ∀ u w, ∃ Γ : ColouredGraph C σ U,
      G.AgreeOutside Γ.toGraphData (h '' unitSquare) ∧ IsWindow Γ.toGraphData h a a' i r u w := by
    intro u w
    obtain ⟨Γ₁, ha₁, hW₁⟩ := hW₀.exists_top hQU hd hhQ Γ₀ u
    obtain ⟨Γ₂, ha₂, hW₂⟩ := hW₁.halfTurn.exists_top hQU hd' hhQ' Γ₁ w
    refine ⟨Γ₂, AgreeOutside.trans (AgreeOutside.trans hag₀
      (agreeOutside_mono (image_mono htop) ha₁))
      (himg' ▸ agreeOutside_mono (image_mono htop) ha₂), ?_⟩
    have := hW₂.halfTurn
    rwa [hback] at this
  choose F hFa hFW using hall
  have huniq : ∀ Γ u w, G.AgreeOutside Γ.toGraphData (h '' unitSquare) →
      IsWindow Γ.toGraphData h a a' i r u w → f Γ = f (F u w) :=
    fun Γ u w ha hW => hW.eq hf hQU hd hhQ (hFW u w)
      (AgreeOutside.trans ⟨ha.2, ha.1⟩ (hFa u w))
  refine ⟨LinearMap.mk₂ k (fun u w => f (F u w)) (fun u u' w => ?_) (fun c u w => ?_)
    (fun u w w' => ?_) (fun c u w => ?_), huniq⟩
  · have := IsWindow.sum_smul_eq_zero hf hQU hd hhQ G ![(1 : k), 1, -1]
      ![F u w, F u' w, F (u + u') w] ![u, u', u + u']
      (fun j => by fin_cases j <;> exact hFW _ _) (fun j => by fin_cases j <;> exact hFa _ _)
      (by simp [Fin.sum_univ_three]; abel)
    simp [Fin.sum_univ_three, ← sub_eq_add_neg, sub_eq_zero] at this
    exact this.symm
  · have := IsWindow.sum_smul_eq_zero hf hQU hd hhQ G ![c, -1]
      ![F u w, F (c • u) w] ![u, c • u]
      (fun j => by fin_cases j <;> exact hFW _ _) (fun j => by fin_cases j <;> exact hFa _ _)
      (by simp [Fin.sum_univ_two])
    simp [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] at this
    exact this.symm
  · have := IsWindow.sum_smul_eq_zero hf hQU hd' hhQ' G ![(1 : k), 1, -1]
      ![F u w, F u w', F u (w + w')] ![w, w', w + w']
      (fun j => by fin_cases j <;> exact (hFW _ _).halfTurn)
      (fun j => by fin_cases j <;> exact himg'.symm ▸ hFa _ _)
      (by simp [Fin.sum_univ_three]; abel)
    simp [Fin.sum_univ_three, ← sub_eq_add_neg, sub_eq_zero] at this
    exact this.symm
  · have := IsWindow.sum_smul_eq_zero hf hQU hd' hhQ' G ![c, -1]
      ![F u w, F u (c • w)] ![w, c • w]
      (fun j => by fin_cases j <;> exact (hFW _ _).halfTurn)
      (fun j => by fin_cases j <;> exact himg'.symm ▸ hFa _ _)
      (by simp [Fin.sum_univ_two])
    simp [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] at this
    exact this.symm

end BordismPresentation.StringNets
