import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndStars
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndWords
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Split
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr
import Canon.Lemmas.BordismPresentation.StringNet.Value.Ends
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide

/-!
# A band with one strand in its middle

The legs on the top of a band bundle into one leg across the middle line, between one vertex in
each half: this changes no value, and near the middle line only the straight strand is left.

## Main definitions and results

* `BordismPresentation.StringNets.IsSplitBand`: such a band.
* `BordismPresentation.StringNets.exists_splitBand`: the surgery.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

theorem re_conj_I_mul (z : ℂ) : (conj Complex.I * z).re = z.im := by
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {h : ℂ → S}

/-- One vertex in each half, the others' legs on the bottom and the top, and a strand of colour
`A` between them upwards through the centre. -/
def IsSplitBand (G : GraphData C S) (h : ℂ → S) (A : C) : Prop :=
  ∃ (v₁ v₂ : Fin G.numVertices) (P Q : List ℂ), (∀ p ∈ P, p.im = 0) ∧ (∀ p ∈ Q, p.im = 1) ∧
    G.IsStar h (unitSquare ∩ lowerSide Complex.I (1 / 2)) v₁ lowerCentre (P ++ [squareCentre]) ∧
    G.IsStar h (unitSquare ∩ upperSide Complex.I (1 / 2)) v₂ upperCentre (squareCentre :: Q) ∧
    (G.ends v₁)[P.length]? = some (A, true) ∧ (G.ends v₂)[0]? = some (A, false)

variable {G : GraphData C S} {A : C}

/-- The strand below the centre. -/
theorem IsSplitBand.strand_lower (H : IsSplitBand G h A) : ∃ (e : Fin G.numEdges) (ψ : ℝ → ℝ),
    G.colour e = A ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.germ (e, true) (ψ t) = h ⟨1 / 2, (1 + t) / 4⟩ := by
  obtain ⟨v₁, -, P, -, -, -, hs, -, he, -⟩ := H
  obtain ⟨⟨e, b⟩, ha, hab⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans he)
  obtain ⟨hA, rfl⟩ := Prod.mk.injEq .. ▸ hab
  obtain ⟨ψ, -, pm, pc, pI, pg⟩ := hs.2.2.2.2.1 P.length _ squareCentre ha (by simp)
  refine ⟨e, ψ, hA, pm, pc, pI, fun t ht => (pg t ht).trans (congrArg h ?_)⟩
  apply Complex.ext <;> simp [lowerCentre] <;> ring

/-- The strand above the centre. -/
theorem IsSplitBand.strand_upper (H : IsSplitBand G h A) : ∃ (e : Fin G.numEdges) (ψ : ℝ → ℝ),
    G.colour e = A ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.germ (e, false) (ψ t) = h ⟨1 / 2, (3 - t) / 4⟩ := by
  obtain ⟨-, v₂, -, Q, -, -, -, hs, -, he⟩ := H
  obtain ⟨⟨e, b⟩, ha, hab⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans he)
  obtain ⟨hA, rfl⟩ := Prod.mk.injEq .. ▸ hab
  obtain ⟨ψ, -, pm, pc, pI, pg⟩ := hs.2.2.2.2.1 0 _ squareCentre ha (by simp)
  refine ⟨e, ψ, hA, pm, pc, pI, fun t ht => (pg t ht).trans (congrArg h ?_)⟩
  apply Complex.ext <;> simp [upperCentre] <;> ring

/-- Near the middle line the band carries the strand alone. -/
theorem IsSplitBand.middle (H : IsSplitBand G h A) (hinj : InjOn h unitSquare) {w : ℂ}
    (hw : w ∈ unitSquare) (hlo : 1 / 4 < w.im) (hhi : w.im < 3 / 4) :
    h w ∉ range G.vertex ∧ (h w ∈ G.support → w.re = 1 / 2) := by
  obtain ⟨v₁, v₂, P, Q, hP, hQ, hs₁, hs₂, -, -⟩ := H
  have hhalf : (w.im ≤ 1 / 2 ∧ h w ∈ h '' (unitSquare ∩ lowerSide Complex.I (1 / 2))) ∨
      (1 / 2 ≤ w.im ∧ h w ∈ h '' (unitSquare ∩ upperSide Complex.I (1 / 2))) := by
    rcases le_total w.im (1 / 2) with hle | hle
    · exact .inl ⟨hle, w, ⟨hw, show (conj Complex.I * w).re ≤ 1 / 2 by rwa [re_conj_I_mul]⟩, rfl⟩
    · exact .inr ⟨hle, w, ⟨hw, show 1 / 2 ≤ (conj Complex.I * w).re by rwa [re_conj_I_mul]⟩, rfl⟩
  have hlc : lowerCentre ∈ unitSquare := interior_subset (interior_mono inter_subset_left hs₁.1)
  have huc : upperCentre ∈ unitSquare := interior_subset (interior_mono inter_subset_left hs₂.1)
  have hnv : h w ∉ range G.vertex := by
    rintro ⟨u, hu⟩
    rcases hhalf with ⟨-, hm⟩ | ⟨-, hm⟩
    · obtain rfl := hs₁.2.2.2.2.2.1 u (hu ▸ hm)
      rw [hs₁.2.2.2.1] at hu
      have := congrArg Complex.im (hinj hlc hw hu)
      norm_num [lowerCentre] at this
      linarith
    · obtain rfl := hs₂.2.2.2.2.2.1 u (hu ▸ hm)
      rw [hs₂.2.2.2.1] at hu
      have := congrArg Complex.im (hinj huc hw hu)
      norm_num [upperCentre] at this
      linarith
  refine ⟨hnv, fun hws => ?_⟩
  rcases hws with hv | hws
  · exact absurd hv hnv
  obtain ⟨e, t, ht, hte⟩ := mem_iUnion.1 hws
  -- it is on one of the segments, and only the one to the centre reaches so far
  have key : ∀ {z : ℂ} {c y : ℂ}, z ∈ unitSquare → c ∈ unitSquare → y ∈ segment ℝ z c →
      h y = h w → w ∈ segment ℝ z c := fun hz hc hy hyw =>
    hinj (isPiece_unitSquare.convex.segment_subset hz hc hy) hw hyw ▸ hy
  have hfr : ∀ {K : Set ℂ} {z : ℂ}, IsPiece K → K ⊆ unitSquare → z ∈ frontier K → z ∈ unitSquare :=
    fun hK hsub hz => hsub (hK.frontier_subset hz)
  rcases hhalf with ⟨-, hm⟩ | ⟨-, hm⟩
  · obtain ⟨z, hz, y, hy, hye⟩ := hs₁.2.2.2.2.2.2 e t ht (hte ▸ hm)
    obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 (key hlc
      (hfr (isPiece_unitSquare.inter_lowerSide _ _) inter_subset_left (hs₁.2.1 z hz)) hy
      (hye.trans hte))
    rcases List.mem_append.1 hz with hz | hz
    · simp [lowerCentre, hP z hz] at hlo
      nlinarith [hr.1]
    · rw [List.mem_singleton.1 hz]
      simp [lowerCentre]
      ring
  · obtain ⟨z, hz, y, hy, hye⟩ := hs₂.2.2.2.2.2.2 e t ht (hte ▸ hm)
    obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 (key huc
      (hfr (isPiece_unitSquare.inter_upperSide _ _) inter_subset_left (hs₂.2.1 z hz)) hy
      (hye.trans hte))
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [upperCentre]
      ring
    · simp [upperCentre, hQ z hz] at hhi
      nlinarith [hr.1]

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

omit [T2Space S] in
/-- Graphs that agree off the band have the same middle. -/
theorem IsSplitBand.of_agreeOutside {G G' : ColouredGraph C σ U}
    (H : IsSplitBand G.toGraphData h A) {K : Set S} (hK : IsClosed K)
    (ha : G.AgreeOutside G'.toGraphData K) (hdis : Disjoint (h '' unitSquare) K) :
    IsSplitBand G'.toGraphData h A := by
  obtain ⟨v₁, v₂, P, Q, hP, hQ, hs₁, hs₂, h₁, h₂⟩ := H
  obtain ⟨v₁', he₁, -, hs₁'⟩ := exists_isStar_of_agreeOutside hK ha
    (isPiece_unitSquare.inter_lowerSide _ _) (hdis.mono_left (image_mono inter_subset_left)) hs₁
  obtain ⟨v₂', he₂, -, hs₂'⟩ := exists_isStar_of_agreeOutside hK ha
    (isPiece_unitSquare.inter_upperSide _ _) (hdis.mono_left (image_mono inter_subset_left)) hs₂
  exact ⟨v₁', v₂', P, Q, hP, hQ, hs₁', hs₂', he₁ ▸ h₁, he₂ ▸ h₂⟩

/-- With a value on legs at the points of a star, its half-edges have the colours of these legs. -/
theorem ends_eq_of_isStar [PivotalCategoryB C] (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    {Q : Set ℂ} (hQ : IsPiece Q) {L : List (Leg C)} {a : 𝟙_ C ⟶ legsObj L}
    {v : Fin G.numVertices} {m : ℂ} (hs : G.IsStar h Q v m (L.map Leg.point))
    (hv : HasValue G.toGraphData h Q L a) : G.ends v = L.map Leg.colour := by
  set L' : List (Leg C) := ((L.map Leg.point).zip (G.ends v)).map fun p => ⟨p.1, p.2⟩
  have hq : (L.map Leg.point).length = (G.ends v).length := by
    rw [hs.2.2.1]
    exact (List.length_map _).symm
  have hp : L'.map Leg.point = L.map Leg.point := by
    simpa [L', Function.comp_def] using List.map_fst_zip hq.le
  have hcol : G.ends v = L'.map Leg.colour := by
    simpa [L', Function.comp_def] using (List.map_snd_zip hq.ge).symm
  have H' := hasLegs_of_isStar G hd hQ hcol (hp.symm ▸ hs)
  have H := hasLegs_of_hasValue G hd hv hQ
  rw [hcol]
  refine congrArg (List.map Leg.colour) (List.ext_getElem (by simpa using congrArg List.length hp)
    fun i hi hi' => IsLegAt.colour_eq G (H'.isLegAt _ (List.getElem_mem hi))
      (H.isLegAt _ (List.getElem_mem hi')) ?_)
  have := List.getElem_of_eq hp (i := i) (by simpa using hi)
  simpa using this

variable [PivotalCategoryB C]

/-- **The legs on the top of a band bundle into one strand across the middle.** -/
theorem exists_splitBand (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U h)
    {Lb Lt : List (Leg C)} (hS : IsSideLegs Lb [] Lt []) {c : 𝟙_ C ⟶ legsObj (Lb ++ Lt)}
    (hv : HasValue G.toGraphData h unitSquare (Lb ++ Lt) c) :
    ∃ G' : ColouredGraph C σ U, G.AgreeOutside G'.toGraphData (h '' unitSquare) ∧
      IsSplitBand G'.toGraphData h (lineObj (Lt.map Leg.colour)) ∧
      HasValue G'.toGraphData h unitSquare (Lb ++ Lt) c := by
  set T := Lt.map Leg.colour with hT
  set x : Leg C := ⟨squareCentre, (lineObj T, true)⟩ with hx
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hbi : ∀ y ∈ Lb, y.point.im = 0 ∧ y.point.re ∈ Ioo (0 : ℝ) 1 := hS.bottom
  have hti : ∀ y ∈ Lt, y.point.im = 1 ∧ y.point.re ∈ Ioo (0 : ℝ) 1 := hS.top
  have hfr : ∀ {z : ℂ}, z ∈ unitSquare → z.im = 0 ∨ z.im = 1 ∨ z.re = 0 ∨ z.re = 1 →
      z ∈ frontier unitSquare := fun {z} hz h' => ⟨subset_closure hz, fun hin => by
    rw [interior_unitSquare] at hin
    obtain ⟨⟨a, b⟩, c, e⟩ := hin
    rcases h' with h' | h' | h' | h' <;> linarith⟩
  have hc : IsCutLegs unitSquare Complex.I (1 / 2) Lb [x] Lt := by
    have hord : IsSideLegs Lb [⟨⟨1, 1 / 2⟩, (lineObj T, true)⟩] Lt
        [⟨⟨0, 1 / 2⟩, (lineObj T, true)⟩] :=
      ⟨hS.bottom_order, List.pairwise_singleton _ _, hS.top_order, List.pairwise_singleton _ _,
        hS.bottom, fun y hy => by simp [List.mem_singleton.1 hy]; norm_num, hS.top,
        fun y hy => by simp [List.mem_singleton.1 hy]; norm_num⟩
    have h1 := IsCcwList.append_comm (z := squareCentre) (pos := Leg.point)
      (U := Lb ++ (⟨⟨1, 1 / 2⟩, (lineObj T, true)⟩ :: Lt))
      (V := [(⟨⟨0, 1 / 2⟩, (lineObj T, true)⟩ : Leg C)])
      (by simpa [List.append_assoc] using hord.isRimList.isCcwList)
    refine IsCutLegs.of_isCcwList isPiece_unitSquare hI (z := squareCentre)
      squareCentre_mem_interior (s := ⟨0, 1 / 2⟩) (t := ⟨1, 1 / 2⟩)
      (hfr ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩ (by simp))
      (hfr ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩ (by simp))
      (by simp) (by simp) (by simp) (fun y hy => ?_) (fun y hy => ?_)
      (List.pairwise_singleton _ _) ?_
    · rw [List.mem_singleton.1 hy]
      exact ⟨squareCentre_mem_interior, by simp [hx]⟩
    · rw [re_conj_I_mul]
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨e, u⟩ := hbi y hy
        exact ⟨hfr ⟨Ioo_subset_Icc_self u, by simp [e]⟩ (.inl e), by rw [e]; norm_num⟩
      · obtain ⟨e, u⟩ := hti y hy
        exact ⟨hfr ⟨Ioo_subset_Icc_self u, by simp [e]⟩ (.inr (.inl e)), by rw [e]; norm_num⟩
    · have h2 := (List.triplewise_map (f := Leg.point)
        (p' := fun p q r => Ccw squareCentre (id p) (id q) (id r))).2 h1
      simpa [IsCcwList] using h2
  have k₁ : (Lb ++ Lt).map Leg.colour = Lb.map Leg.colour ++ (T ++ []) := by simp [hT]
  have k₂ : (Lb ++ [x]).map Leg.colour =
      Lb.map Leg.colour ++ ([(lineObj T, true)] ++ []) := by simp [hx]
  have k₃ : (revFlip flipLeg [x] ++ Lt).map Leg.colour =
      revFlip opposite ([x].map Leg.colour) ++ Lt.map Leg.colour := by
    simp [revFlip, flipLeg]
  let a₁ : legCalculus.Val (Lb ++ [x]) :=
    c ≫ inWord (o := lineLetter) (Lb.map Leg.colour) [] k₁ k₂ (bundle T).inv
  let a₂ : legCalculus.Val (revFlip flipLeg [x] ++ Lt) :=
    linePairing.unbend (X := [(lineObj T, true)]) (bundle T).hom ≫ castLine k₃.symm
  have hlow : lowerCentre ∈ interior (unitSquare ∩ lowerSide Complex.I (1 / 2)) := by
    rw [interior_inter, interior_lowerSide hI]
    exact ⟨interior_unitSquare.symm ▸ ⟨by norm_num [lowerCentre], by norm_num [lowerCentre]⟩,
      by norm_num [lowerCentre]⟩
  have hup : upperCentre ∈ interior (unitSquare ∩ upperSide Complex.I (1 / 2)) := by
    rw [interior_inter, interior_upperSide hI]
    exact ⟨interior_unitSquare.symm ▸ ⟨by norm_num [upperCentre], by norm_num [upperCentre]⟩,
      by norm_num [upperCentre]⟩
  obtain ⟨G', v₁, v₂, ha, hs₁, hs₂, -, -, hv₁, hv₂, hglue⟩ := exists_splitReplace G hd
    isPiece_unitSquare (hasLegs_of_hasValue G hd hv isPiece_unitSquare) hc hlow hup a₁ a₂
  have heq : legCalculus.glue Lb [x] Lt a₁ a₂ = c := by
    refine (legCalculus_glue_eq Lb [x] Lt a₁ a₂ k₂ k₁ k₃).trans ?_
    have hb : linePairing.bend ([x].map Leg.colour) k₃ a₂ = (bundle T).hom := by
      have : ∀ {L : List (C × Bool)} (e : L = revFlip opposite [(lineObj T, true)] ++ T),
          linePairing.bend [(lineObj T, true)] e
            (linePairing.unbend (X := [(lineObj T, true)]) (bundle T).hom ≫ castLine e.symm) =
          (bundle T).hom := fun {L} e => by
        subst e
        rw [show castLine (Eq.refl (revFlip opposite [(lineObj T, true)] ++ T)).symm = 𝟙 _ from rfl,
          Category.comp_id]
        exact linePairing.bend_unbend _ _
      exact this k₃
    rw [hb]
    show (c ≫ inWord (o := lineLetter) (Lb.map Leg.colour) [] k₁ k₂ (bundle T).inv) ≫
      inWord (o := lineLetter) (Lb.map Leg.colour) [] k₂ k₁ (bundle T).hom = c
    rw [Category.assoc, inWord_comp, Iso.inv_hom_id, inWord_id]
    simp [Autonomous.castIso]
  rw [heq] at hglue
  refine ⟨G', ha, ⟨v₁, v₂, Lb.map Leg.point, Lt.map Leg.point,
    List.forall_mem_map.2 fun y hy => (hbi y hy).1,
    List.forall_mem_map.2 fun y hy => (hti y hy).1,
    by simpa [hx] using hs₁, by simpa [hx, revFlip, flipLeg] using hs₂, ?_, ?_⟩, hglue⟩
  · rw [ends_eq_of_isStar G' hd (isPiece_unitSquare.inter_lowerSide _ _) hs₁ hv₁]
    simp [hx, hT]
  · rw [ends_eq_of_isStar G' hd (isPiece_unitSquare.inter_upperSide _ _) hs₂ hv₂]
    simp [hx, hT, revFlip, flipLeg, opposite]

end BordismPresentation.StringNets
