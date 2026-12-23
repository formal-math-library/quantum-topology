/-
Pieces in which strands cross.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BraidModel
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Monotone
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Planar

/-!
# A piece of crossings in layers

A piece without coupons and without turns in which, for depths of the places of the bottom, of
two ribbons seen at one point the one of smaller depth is in front, and in which the ribbons end
at the top in the order that a word of crossings gives, layered for the same depths, has the
braid of the word as value, however often and at whatever heights they cross.

## Main results

* `RibbonGraphB.Diagram.planarValue_braid`: the value.
* `RibbonGraphB.Diagram.planarValue_braid_of_arcs`: the value of a piece of a diagram, read
  from the arcs between the places.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A piece of crossings in layers**: its value is the braid of a layered word that reorders
the places as its ribbons do, the smaller depth in front. -/
theorem planarValue_braid (hθ : TensorCat.IsRibbon θ) {X Y : Boundary C} (T : Diagram X Y)
    (hX : X.IsCentred) (hY : Y.IsCentred)
    (hann : ∀ r, T.graph.annular r = false) (hc : IsEmpty (Fin T.graph.coupons))
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T.strand r) s).2.2 ≠ 0)
    (hframe : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ y > (0 : ℝ), ∃ w : ℝ,
      T.framing r s = y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • deriv (T.strand r) s)
    {d : Fin X.colWord.length → ℕ} {w : List (ℕ × Bool)}
    (hw : IsLayered d w (List.finRange X.colWord.length) = true)
    (hy : braidList w X.colWord = Y.colWord)
    (hends : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ i,
      (T.strand r u).2 = edgePoints X false i → (T.strand r u').2.2 = 1 →
        ∀ j : Fin Y.colWord.length,
          (braidList w (List.finRange X.colWord.length))[j.1]? = some i →
            (T.strand r u').2 = edgePoints Y true j)
    (hfront : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (T.strand r s).2 = (T.strand r' s').2 → (T.strand r s).1 < (T.strand r' s').1 →
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ i i',
          (T.strand r u).2 = edgePoints X false i → (T.strand r' u').2 = edgePoints X false i' →
            d i' < d i) :
    planarValue hθ T hX hY = braidTo signedObj w hy := by
  -- equal depths are told apart by the places
  set d' : Fin X.colWord.length → ℕ := fun i => d i * X.colWord.length + i.1 with hd'
  have hmono' : ∀ i j, d i < d j → d' i < d' j := fun i j h => by
    have h1 : (d i + 1) * X.colWord.length ≤ d j * X.colWord.length := Nat.mul_le_mul_right X.colWord.length h
    have h2 := i.2
    simp only [d']
    rw [Nat.succ_mul] at h1
    omega
  have hinj : Function.Injective fun i => -(d' i : ℝ) := fun i j e => by
    have e' : d' i = d' j := by simpa using e
    rcases lt_trichotomy (d i) (d j) with h | h | h
    · exact absurd e' (hmono' i j h).ne
    · exact Fin.ext (by simpa [d', h] using e')
    · exact absurd e' (hmono' j i h).ne'
  set col := fun k : Fin X.colWord.length => X.colWord.get k
  set l := List.finRange X.colWord.length
  obtain ⟨M, hM, hM0, hM1, hMv⟩ := Lanes.exists_braidLanes hθ col (d := d') w l
    List.mem_finRange (List.nodup_finRange X.colWord.length) (IsLayered.mono hmono' hw)
  obtain ⟨L, hfig, hX0, hY1, hpos0, hfollow⟩ :=
    T.exists_lanes hX hY hann hc hmono hframe (n := X.colWord.length) rfl
  simp only [Fin.cast_eq_self] at hfig hX0 hY1 hpos0
  have hlay : L.Layered fun i => -(d' i : ℝ) := by
    intro s i j he hlt
    have hij : i ≠ j := fun e => (e ▸ hlt).false
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · refine lt_of_le_of_ne (not_lt.1 fun hgt => ?_)
        fun e => hij (L.pos_injective i j s (Prod.ext e he))
      obtain ⟨ri, hri⟩ := hfollow i
      obtain ⟨rj, hrj⟩ := hfollow j
      obtain ⟨si, hsi, ei⟩ := hri s hs
      obtain ⟨sj, hsj, ej⟩ := hrj s hs
      obtain ⟨ui, hui, fi⟩ := hri 0 (by simp)
      obtain ⟨uj, huj, fj⟩ := hrj 0 (by simp)
      have h := hmono' _ _ (hfront rj ri sj hsj si hsi (by rw [ei, ej, he])
        (by rw [ei, ej]; exact hgt) uj huj ui hui j i (by rw [fj, hpos0 j]; rfl)
        (by rw [fi, hpos0 i]; rfl))
      rw [neg_lt_neg_iff, Nat.cast_lt] at hlt
      exact lt_asymm h hlt
    · obtain ⟨δ, hδ, hL⟩ := L.const_near
      refine absurd ?_ hij
      rcases not_and_or.1 hs with h | h
      · rw [(hL i s).1 (by linarith [not_le.1 h]), (hL j s).1 (by linarith [not_le.1 h])] at he
        exact L.snd_injective_of_fst L.fst_zero he
      · rw [(hL i s).2 (by linarith [not_le.1 h]), (hL j s).2 (by linarith [not_le.1 h])] at he
        exact L.snd_injective_of_fst L.fst_one he
  have hL0 : L.StandsAt 0 l := ⟨List.mem_finRange, (List.pairwise_lt_finRange X.colWord.length).imp
    fun {i j} hij => by
      rw [hpos0 i, hpos0 j]
      exact strictMono_place hX hij⟩
  have hlen : (braidList w l).length = Y.colWord.length := by
    rw [length_braidList, List.length_finRange, ← hy, length_braidList]
  have hL1 : L.StandsAt 1 (braidList w l) :=
    ⟨fun i => (perm_braidList w l).mem_iff.2 (List.mem_finRange i), by
      have hpos1 : ∀ (q : ℕ) (hq : q < (braidList w l).length),
          (L.pos (braidList w l)[q] 1).2 = place Y ⟨q, hlen ▸ hq⟩ := by
        intro q hq
        obtain ⟨r, hr⟩ := hfollow (braidList w l)[q]
        obtain ⟨u, hu, e⟩ := hr 0 (by simp)
        obtain ⟨u', hu', e'⟩ := hr 1 (by simp)
        have h := hends r u hu u' hu' _ (by rw [e, hpos0]; rfl) (by rw [e']) ⟨q, hlen ▸ hq⟩
          (List.getElem?_eq_getElem hq)
        rw [e'] at h
        exact congrArg Prod.fst h
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [hpos1 a ha, hpos1 b hb]
      exact strictMono_place hY hab⟩
  obtain ⟨e₀, e₁, he⟩ := Lanes.presentedVal_eq_of_orders (fun i => (col i).1) (fun i => (col i).2)
    hθ L M hinj hlay hM (hL0.sameOrder hM0 L.fst_zero M.fst_zero)
    (hL1.sameOrder hM1 L.fst_one M.fst_one) hX hY (M.isCentred_tracks_zero _ _)
    (M.isCentred_tracks_one _ _) hX0 hY1 rfl rfl hfig (MovingPoints.figure_diagram _)
  have w₀ := (L.colWord_of_standsAt col hL0 hX0).trans (M.colWord_of_standsAt col hM0 rfl).symm
  have w₁ := (M.colWord_of_standsAt col hM1 rfl).trans (L.colWord_of_standsAt col hL1 hY1).symm
  have hv := hMv _ _ (M.isCentred_tracks_zero _ _) (M.isCentred_tracks_one _ _)
    (M.tracks (fun i => (col i).1) fun i => (col i).2).diagram rfl rfl
    (MovingPoints.figure_diagram _) (M.colWord_of_standsAt col hM0 rfl)
    (M.colWord_of_standsAt col hM1 rfl).symm
  have hT : planarValue hθ T hX hY = (castIso signedObj w₀).hom ≫
      planarValue hθ (M.tracks (fun i => (col i).1) fun i => (col i).2).diagram
        (M.isCentred_tracks_zero _ _) (M.isCentred_tracks_one _ _) ≫
          (castIso signedObj w₁).hom := by
    rw [← evalObjIso_inv_eqToHom_hom w₀ e₀, ← evalObjIso_inv_eqToHom_hom w₁ e₁]
    simp [planarValue, he]
  rw [hT, hv]
  have cast : ∀ {u v v' : List (C × Bool)} (hu : X.colWord = u) (h : braidList w u = v)
      (hv : v = v') (h' : braidList w X.colWord = v'),
      (castIso signedObj hu).hom ≫ braidTo signedObj w h ≫ (castIso signedObj hv).hom =
        braidTo signedObj w h' := by
    intro u v v' hu h hv h'
    subst hu hv
    simp
  simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
  exact cast _ _ _ hy

/-- **A piece of crossings in layers, read from its arcs.** In a piece of a diagram framed
towards the viewer the arcs from the places of the bottom end at the top in the order of the
word, and of two arcs seen at one point the one of smaller depth is in front. -/
theorem planarValue_braid_of_arcs (hθ : TensorCat.IsRibbon θ) {B B' X Y : Boundary C}
    {E : Diagram B B'} {T : Diagram X Y} {a b : ℝ} (h : IsPiece T E a b) (hab : a < b)
    (hX : X.IsCentred) (hY : Y.IsCentred)
    (hc : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ Icc a b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
      (deriv (E.strand r) s).2.2 ≠ 0)
    (hframe : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, E.framing r s = (1, 0, 0))
    {d : Fin X.colWord.length → ℕ} {w : List (ℕ × Bool)}
    (hw : IsLayered d w (List.finRange X.colWord.length) = true)
    (hy : braidList w X.colWord = Y.colWord)
    (arc : Fin X.colWord.length → Fin E.graph.ribbons) (s₀ s₁ : Fin X.colWord.length → ℝ)
    (harc : ∀ i, s₀ i ∈ Icc (0 : ℝ) 1 ∧ s₁ i ∈ Icc (0 : ℝ) 1 ∧
      (∀ s ∈ uIcc (s₀ i) (s₁ i), (E.strand (arc i) s).2.2 ∈ Icc a b) ∧
      scaleTrace a b (E.strand (arc i) (s₀ i)).2 = edgePoints X false i ∧
      ∀ j : Fin Y.colWord.length,
        (braidList w (List.finRange X.colWord.length))[j.1]? = some i →
          scaleTrace a b (E.strand (arc i) (s₁ i)).2 = edgePoints Y true j)
    (hfront : ∀ i i', ∀ s ∈ uIcc (s₀ i) (s₁ i), ∀ s' ∈ uIcc (s₀ i') (s₁ i'),
      (E.strand (arc i) s).2 = (E.strand (arc i') s').2 →
        (E.strand (arc i) s).1 < (E.strand (arc i') s').1 → d i' < d i) :
    planarValue hθ T hX hY = braidTo signedObj w hy := by
  have hcT : IsEmpty (Fin T.graph.coupons) := ⟨fun c => by
    obtain ⟨c', ⟨q, hq, hqab⟩, -⟩ := h.exists_coupon c
    exact hc c' q hq hqab⟩
  have hannT : ∀ r, T.graph.annular r = false := fun r => by
    by_contra hr
    obtain ⟨s, hs, -, -, h0, -⟩ := T.exists_horizontal_of_annular r (by simpa using hr)
    obtain ⟨r', s', hs', hm, -, hz⟩ := h.exists_horizontal hab r hs h0
    exact hmono r' s' hs' hm hz
  have hmonoT : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (T.strand r) s).2.2 ≠ 0 := fun r s hs h0 => by
    obtain ⟨r', s', hs', hm, -, hz⟩ := h.exists_horizontal hab r hs h0
    exact hmono r' s' hs' hm hz
  -- the ribbon of the piece over an arc
  have hlift : ∀ i, ∃ ρ, ∃ u₀ ∈ Icc (0 : ℝ) 1, ∃ u₁ ∈ Icc (0 : ℝ) 1,
      (T.strand ρ u₀).2 = edgePoints X false i ∧ T.strand ρ u₁ =
        scaleHeight a b (E.strand (arc i) (s₁ i)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ uIcc (s₀ i) (s₁ i),
        T.strand ρ u = scaleHeight a b (E.strand (arc i) s) := by
    intro i
    obtain ⟨h₀, h₁, hmem, hb₀, hb₁⟩ := harc i
    set m := braidList w (List.finRange X.colWord.length)
    have hm : i ∈ m := (perm_braidList w _).mem_iff.2 (List.mem_finRange i)
    have hj : m.idxOf i < Y.colWord.length := by
      have := List.idxOf_lt_length_iff.2 hm
      simp only [m, length_braidList, List.length_finRange] at this
      exact lt_of_lt_of_eq this ((length_braidList w X.colWord).symm.trans (congrArg List.length hy))
    have hji : m[m.idxOf i]? = some i := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm), List.getElem_idxOf]
    set K := (fun s => scaleHeight a b (E.strand (arc i) s)) '' uIcc (s₀ i) (s₁ i)
    have hK : _root_.IsPreconnected K := by
      refine isPreconnected_uIcc.image _ ?_
      have hcs := (E.strand_contDiff (arc i)).continuous
      exact ((hcs.fst).prodMk ((hcs.snd.fst).prodMk
        ((hcs.snd.snd.sub continuous_const).div_const _))).continuousOn
    have hsub : K ⊆ ⋃ ρ, T.strand ρ '' Icc 0 1 := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨ρ, u, hu, e, -⟩ := h.exists_of_point (arc i) (uIcc_subset_Icc h₀ h₁ hs) (hmem s hs)
      exact mem_iUnion.2 ⟨ρ, u, hu, e⟩
    obtain ⟨ρ, hρ⟩ := mem_iUnion.1 (hsub (mem_image_of_mem _ left_mem_uIcc))
    have hin : K ⊆ T.strand ρ '' Icc 0 1 := fun q hq =>
      T.exists_ribbon_of_preconnected hK hsub (mem_image_of_mem _ left_mem_uIcc) hq hρ
    obtain ⟨u₀, hu₀, e₀⟩ := hρ
    obtain ⟨u₁, hu₁, e₁⟩ := hin (mem_image_of_mem _ right_mem_uIcc)
    have g₀ : (T.strand ρ u₀).2 = edgePoints X false i := (congrArg Prod.snd e₀).trans hb₀
    have g₁ : (T.strand ρ u₁).2 = edgePoints Y true ⟨_, hj⟩ :=
      (congrArg Prod.snd e₁).trans (hb₁ ⟨_, hj⟩ hji)
    refine ⟨ρ, u₀, hu₀, u₁, hu₁, g₀, e₁, fun u hu => ?_⟩
    -- the arc reaches every height of the piece
    have hKh : uIcc (0 : ℝ) 1 ⊆ (fun q : ℝ × ℝ × ℝ => q.2.2) '' K :=
      (hK.image _ continuous_snd.snd.continuousOn).ordConnected.uIcc_subset
        ⟨_, ⟨_, left_mem_uIcc, rfl⟩, (congrArg Prod.snd hb₀).trans rfl⟩
        ⟨_, ⟨_, right_mem_uIcc, rfl⟩, (congrArg Prod.snd (hb₁ ⟨_, hj⟩ hji)).trans rfl⟩
    have hu' : ribbonHeight T ρ u ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      have hm := image_ribbonHeight hmonoT ρ ▸ mem_image_of_mem (ribbonHeight T ρ) hu
      have hend : ∀ e, ribbonHeight T ρ (level e) ∈ Icc (0 : ℝ) 1 := fun e => by
        obtain ⟨top, x, -, -, -, g, -⟩ := T.free_end (ρ, e) ⟨hannT ρ, fun c => (hcT.false c).elim⟩
        rw [ribbonHeight, g]
        cases top <;> simp [level]
      exact uIcc_subset_Icc (hend false) (hend true) hm
    obtain ⟨q, ⟨s, hs, rfl⟩, hq⟩ := hKh hu'
    obtain ⟨u', hu'', e'⟩ := hin ⟨s, hs, rfl⟩
    obtain rfl := injOn_ribbonHeight hmonoT ρ hu'' hu
      ((congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e').trans hq)
    exact ⟨s, hs, e'⟩
  choose ρ u₀ hu₀ u₁ hu₁ hg₀ hg₁ hρ using hlift
  -- a ribbon at a place of the bottom is the one over its arc
  have huniq : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, (T.strand r u).2 = edgePoints X false i →
      r = ρ i := by
    intro r u hu i e
    have hfst : ∀ (r : Fin T.graph.ribbons), ∀ u ∈ Icc (0 : ℝ) 1, (T.strand r u).2.2 = 0 →
        (T.strand r u).1 = 1 / 2 := by
      intro r u hu h0
      by_cases hfree : ∀ e, T.graph.IsFree (r, e) → u ≠ level e
      · exact absurd h0 (T.strand_mem_openCube r u hu hfree).2.1.ne'
      · push Not at hfree
        obtain ⟨e, hf, rfl⟩ := hfree
        obtain ⟨top, x, hx', -, -, g, -⟩ := T.free_end (r, e) hf
        rw [g]
        cases top
        · exact (hX x hx').1
        · exact (hY x hx').1
    have z : (edgePoints X false i).2 = 0 := by simp [edgePoints, level]
    exact (T.strand_injective _ _ _ _ hu (hu₀ i) (Prod.ext
      ((hfst r u hu ((congrArg Prod.snd e).trans z)).trans
        (hfst _ _ (hu₀ i) ((congrArg Prod.snd (hg₀ i)).trans z)).symm)
      (e.trans (hg₀ i).symm))).1
  refine T.planarValue_braid hθ hX hY hannT hcT hmonoT (fun r s hs => ?_) hw hy
    (fun r u hu u' hu' i e e' j hj => ?_) (fun r r' s hs s' hs' e hlt u hu u' hu' i i' g g' => ?_)
  · obtain ⟨r', s', hs', -, -, -, ⟨x, hx', hv⟩, y, hy', w, hf⟩ := h.exists_point r hs
    refine ⟨y, hy', w / (x * outward (E.graph.dir r')) * outward (T.graph.dir r), ?_⟩
    rw [hf, hframe r' s' hs', map_add, map_smul, map_smul, slabDeriv_apply, mul_smul, hv,
      smul_smul, div_mul_cancel₀ _ (by cases E.graph.dir r' <;> simp [outward, hx'.ne'])]
    simp
  · obtain rfl := huniq r u hu i e
    have hz : (T.strand (ρ i) (u₁ i)).2 = edgePoints Y true j :=
      (congrArg Prod.snd (hg₁ i)).trans ((harc i).2.2.2.2 j hj)
    obtain rfl : u' = u₁ i := injOn_ribbonHeight hmonoT (ρ i) hu' (hu₁ i)
      (e'.trans ((congrArg Prod.snd hz).trans (by simp [edgePoints, level])).symm)
    exact hz
  · obtain rfl := huniq r u hu i g
    obtain rfl := huniq r' u' hu' i' g'
    obtain ⟨σ, hσ, eσ⟩ := hρ i s hs
    obtain ⟨σ', hσ', eσ'⟩ := hρ i' s' hs'
    rw [eσ, eσ'] at e hlt
    exact hfront i i' σ hσ σ' hσ' (scaleTrace_injective hab e) hlt

end RibbonGraphB.Diagram

end
