/-
Pieces of nets on the generic net of circles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.FineCover
import Canon.Lemmas.DefectTQFT.FRS.Net.Overlay

/-!
# Pieces of nets in small discs

Over a fine covering, a common part `B` of the given nets with all circles is a net whose circles
are connected along the covered part, and so is what results from adding the parts of some of the
given nets in some of the discs. Adding one such part is a move
(`DefectTQFT.Net.FineCover.related_pieces_insert`).
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net.FineCover

noncomputable section

variable {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {M K : Set X} {𝒢 : Set (Set X)} {δ : ℝ} (g : FineCover M K 𝒢 δ)

/-- All circles of the covering. -/
def circlesAll : Set X := ⋃ i, (g.disc i).rim

/-- The set `B` and the circles, with the part of the net `A i` in the `i`-th disc for `i ∈ S`. -/
def pieces (B : Set X) (A : Fin g.n → Set X) (S : Finset (Fin g.n)) : Set X :=
  B ∪ g.circlesAll ∪ ⋃ i ∈ S, A i ∩ (g.disc i).carrier

/-- **Discs that meet have circles that meet.** -/
theorem rim_inter_nonempty (hconn : IsSpread (univ : Set X) δ) {i j : Fin g.n}
    (h : ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty) :
    ((g.disc i).rim ∩ (g.disc j).rim).Nonempty := by
  by_cases hij : i = j
  · subst hij
    rw [inter_self]
    exact Disc.rim_nonempty _
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  -- each circle lies inside the other disc
  have hin : ∀ a b : Fin g.n, a ≠ b → Disjoint (g.disc a).rim (g.disc b).rim →
      ((g.disc a).carrier ∩ (g.disc b).carrier).Nonempty →
      (g.disc a).rim ⊆ (g.disc b).openPart := by
    intro a b hab hd hmeet
    have hsub : (g.disc a).rim ⊆ (g.disc b).openPart ∪ (g.disc b).carrierᶜ := fun y hy => by
      by_cases hyb : y ∈ (g.disc b).carrier
      · exact Or.inl (((g.disc b).openPart_union_rim.symm ▸ hyb).resolve_right
          (hd.notMem_of_mem_left hy))
      · exact Or.inr hyb
    have hopen : IsOpen (g.disc b).carrierᶜ := (g.disc b).isClosed_carrier.isOpen_compl
    have hdis : Disjoint (g.disc b).openPart (g.disc b).carrierᶜ :=
      disjoint_compl_right.mono_left (g.disc b).openPart_subset_carrier
    by_cases hne' : ((g.disc a).rim ∩ (g.disc b).openPart).Nonempty
    · exact (g.disc a).isPreconnected_rim.subset_left_of_subset_union
        (g.disc b).isOpen_openPart hopen hdis hsub hne'
    · -- otherwise the disc `b` lies inside the disc `a`
      refine absurd ((g.disc b).openPart_subset_carrier.trans ?_)
        (g.irredundant b a (Ne.symm hab))
      have hout : (g.disc a).rim ⊆ (g.disc b).carrierᶜ := fun y hy =>
        (hsub hy).resolve_left fun h' => hne' ⟨y, hy, h'⟩
      refine (g.disc b).isPreconnected_carrier.subset_left_of_subset_union
        (g.disc a).isOpen_openPart (g.disc a).isClosed_carrier.isOpen_compl
        (disjoint_compl_right.mono_left (g.disc a).openPart_subset_carrier) (fun y hy => ?_) ?_
      · by_cases hya : y ∈ (g.disc a).carrier
        · exact Or.inl (((g.disc a).openPart_union_rim.symm ▸ hya).resolve_right
            fun hr => hout hr hy)
        · exact Or.inr hya
      · obtain ⟨z, hza, hzb⟩ := hmeet
        exact ⟨z, hzb, ((g.disc a).openPart_union_rim.symm ▸ hza).resolve_right
          fun hr => hout hr hzb⟩
  have h1 := hin i j hij hne h
  have h2 := hin j i (Ne.symm hij) hne.symm (inter_comm _ _ ▸ h)
  -- so the two open discs are clopen, and small
  set U := (g.disc i).openPart ∪ (g.disc j).openPart with hU
  have hUo : IsOpen U := (g.disc i).isOpen_openPart.union (g.disc j).isOpen_openPart
  have hUeq : U = (g.disc i).carrier ∪ (g.disc j).carrier := by
    refine Subset.antisymm (union_subset_union (g.disc i).openPart_subset_carrier
      (g.disc j).openPart_subset_carrier) ?_
    rintro y (hy | hy)
    · exact ((g.disc i).openPart_union_rim.symm ▸ hy).elim Or.inl fun hr => Or.inr (h1 hr)
    · exact ((g.disc j).openPart_union_rim.symm ▸ hy).elim Or.inr fun hr => Or.inl (h2 hr)
  have hUc : IsClosed U := hUeq ▸ (g.disc i).isClosed_carrier.union (g.disc j).isClosed_carrier
  obtain ⟨z, hzi, hzj⟩ := h
  obtain ⟨C, hC, -, hzC, y, hyC, hdist⟩ := hconn z (mem_univ z)
  have hzU : z ∈ U := by rw [hUeq]; exact Or.inl hzi
  have hCU : C ⊆ U := by
    refine hC.subset_left_of_subset_union hUo hUc.isOpen_compl disjoint_compl_right
      (fun w _ => ?_) ⟨z, hzC, hzU⟩
    exact em (w ∈ U)
  have hpos : 0 ≤ dist z z := dist_nonneg
  rcases (hUeq ▸ hCU hyC) with hy | hy
  · linarith [g.small i z hzi y hy, g.small i z hzi z hzi]
  · linarith [g.small j z hzj y hy, g.small j z hzj z hzj]

/-- **The circles are connected in each component.** A connected set through a disc reaches only
discs whose circles are joined to that of the disc by circles. -/
theorem exists_connected_circles (hconn : IsSpread (univ : Set X) δ) (i : Fin g.n) {C : Set X}
    (hC : IsPreconnected C) (hCK : C ⊆ K) (hCi : (C ∩ (g.disc i).carrier).Nonempty) {y : X}
    (hy : y ∈ C) :
    ∃ j, y ∈ (g.disc j).openPart ∧ ∃ C', IsPreconnected C' ∧ C' ⊆ g.circlesAll ∧
      (g.disc i).rim ⊆ C' ∧ (g.disc j).rim ⊆ C' := by
  classical
  set R := fun a b => ((g.disc a).rim ∩ (g.disc b).rim).Nonempty with hR
  set J := {a | Relation.ReflTransGen R i a} with hJ
  have hJconn : IsPreconnected (⋃ a ∈ J, (g.disc a).rim) := by
    refine IsPreconnected.biUnion_of_reflTransGen (fun a _ => (g.disc a).isPreconnected_rim)
      fun a ha b hb => ?_
    have hsymm : ∀ a b, R a b → R b a := fun a b h => h.mono (inter_comm _ _).le
    have key : ∀ b, Relation.ReflTransGen R i b → Relation.ReflTransGen
        (fun p q : Fin g.n => ((g.disc p).rim ∩ (g.disc q).rim).Nonempty ∧ p ∈ J) i b ∧
        Relation.ReflTransGen
        (fun p q : Fin g.n => ((g.disc p).rim ∩ (g.disc q).rim).Nonempty ∧ p ∈ J) b i := by
      intro b hb
      induction hb with
      | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | tail hab hbc ih =>
        exact ⟨ih.1.tail ⟨hbc, hab⟩, ih.2.head ⟨hsymm _ _ hbc, hab.tail hbc⟩⟩
    exact (key a ha).2.trans (key b hb).1
  set O := ⋃ a ∈ J, (g.disc a).openPart with hO
  set O' := ⋃ a ∈ Jᶜ, (g.disc a).openPart with hO'
  have hdisj : Disjoint O O' := by
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 hw
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 hw'
    exact hb (Relation.ReflTransGen.tail ha (g.rim_inter_nonempty hconn
      ⟨w, (g.disc a).openPart_subset_carrier hwa, (g.disc b).openPart_subset_carrier hwb⟩))
  obtain ⟨z, hzC, hzi⟩ := hCi
  obtain ⟨a, hza⟩ := g.cover z (hCK hzC)
  have hiJ : i ∈ J := Relation.ReflTransGen.refl
  have haJ : a ∈ J := Relation.ReflTransGen.tail hiJ
    (g.rim_inter_nonempty hconn ⟨z, hzi, (g.disc a).openPart_subset_carrier hza⟩)
  have hCO : C ⊆ O := by
    refine hC.subset_left_of_subset_union (isOpen_biUnion fun a _ => (g.disc a).isOpen_openPart)
      (isOpen_biUnion fun a _ => (g.disc a).isOpen_openPart) hdisj (fun w hw => ?_)
      ⟨z, hzC, mem_biUnion haJ hza⟩
    obtain ⟨b, hwb⟩ := g.cover w (hCK hw)
    by_cases hb : b ∈ J
    exacts [Or.inl (mem_biUnion hb hwb), Or.inr (mem_biUnion hb hwb)]
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hCO hy)
  exact ⟨j, hyj, _, hJconn, iUnion₂_subset fun a _ => subset_iUnion (fun a => (g.disc a).rim) a,
    subset_biUnion_of_mem (u := fun a => (g.disc a).rim) hiJ,
    subset_biUnion_of_mem (u := fun a => (g.disc a).rim) hj⟩

/-- The circles joined to one of them leave every small disc. -/
theorem exists_circles_exit (hδ : 0 < δ) (hconn : IsSpread (univ : Set X) δ)
    (hKs : IsSpread K δ) (i : Fin g.n)
    {W : Disc X} (hW : ∀ x ∈ W.carrier, ∀ y ∈ W.carrier, dist x y < δ / 4) :
    ∃ C, IsPreconnected C ∧ C ⊆ g.circlesAll ∧ (g.disc i).rim ⊆ C ∧
      ∃ y ∈ C, y ∉ W.openPart := by
  obtain ⟨p, hp⟩ := (g.disc i).rim_nonempty
  have hctr : (g.disc i).centrePt ∈ (g.disc i).carrier :=
    (g.disc i).openPart_subset_carrier (g.disc i).centrePt_mem_openPart
  obtain ⟨C₀, hC₀, hC₀K, hpC₀, z, hzC₀, hdist⟩ := hKs _ (g.centre_mem i)
  obtain ⟨j, hzj, C, hC, hCK, hiC, hjC⟩ := g.exists_connected_circles hconn i hC₀ hC₀K
    ⟨_, hpC₀, hctr⟩ hzC₀
  refine ⟨C, hC, hCK, hiC, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨q, hq⟩ := (g.disc j).rim_nonempty
  have h1 := hW p (W.openPart_subset_carrier (hall p (hiC hp))) q
    (W.openPart_subset_carrier (hall q (hjC hq)))
  have h2 := g.small j q ((g.disc j).rim_subset_carrier hq) z
    ((g.disc j).openPart_subset_carrier hzj)
  have h3 := g.small i _ hctr p ((g.disc i).rim_subset_carrier hp)
  linarith [dist_triangle4 (g.disc i).centrePt p q z]

/-- A point of one of the nets in a disc is joined inside the disc to the circle. -/
theorem exists_to_rim (hδ : 0 < δ) {G : Set X} (hG : G ∈ 𝒢) (hspread : IsSpread G δ)
    (i : Fin g.n) {x : X} (hx : x ∈ G ∩ (g.disc i).carrier) :
    ∃ C, IsPreconnected C ∧ C ⊆ G ∩ (g.disc i).carrier ∧ x ∈ C ∧
      (C ∩ (g.disc i).rim).Nonempty := by
  have hnet : IsNet G := by simpa using g.nets G hG ∅
  obtain ⟨C, hC, hCG, hxC, y, hyC, hdist⟩ := hspread x hx.1
  obtain ⟨p, hp, hxp⟩ := hnet.exists_linked_rim (g.cuts G hG i) hx hC hCG hxC hyC fun hy => by
    linarith [g.small i x hx.2 y ((g.disc i).openPart_subset_carrier hy)]
  exact ⟨connectedComponentIn (G ∩ (g.disc i).carrier) x, isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _, mem_connectedComponentIn hx, p, hxp, hp.2⟩

/-- Pieces are closed. -/
theorem isClosed_pieces {B : Set X} (hB : B ∈ 𝒢) {A : Fin g.n → Set X}
    {S : Finset (Fin g.n)} (hA : ∀ i ∈ S, A i ∈ 𝒢) :
    IsClosed (⋃ i ∈ S, A i ∩ (g.disc i).carrier) ∧
      IsClosed (g.pieces B A S) := by
  have hcl : ∀ G ∈ 𝒢, IsClosed G := fun G hG => by
    have h := (g.nets G hG ∅).isClosed
    simpa using h
  have h1 : IsClosed (⋃ i ∈ S, A i ∩ (g.disc i).carrier) :=
    S.finite_toSet.isClosed_biUnion fun i hi => (hcl _ (hA i hi)).inter
      (g.disc i).isClosed_carrier
  exact ⟨h1, ((hcl _ hB).union (isClosed_iUnion_of_finite fun i => (g.disc i).isClosed_rim)).union
    h1⟩

/-- **Pieces form a net.** -/
theorem isNet_pieces {B : Set X} (hB : B ∈ 𝒢) {A : Fin g.n → Set X}
    {S : Finset (Fin g.n)} (hA : ∀ i ∈ S, A i ∈ 𝒢)
    (hsame : ∀ i ∈ S, ∀ j ∈ S, ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty → A i = A j)
    (hbd : ∀ i ∈ S, B ⊆ A i) : IsNet (g.pieces B A S) := by
  classical
  have hcl : ∀ G ∈ 𝒢, IsClosed G := fun G hG => by
    have h := (g.nets G hG ∅).isClosed
    simpa using h
  have hK : ∀ G ∈ 𝒢, IsNet (G ∪ g.circlesAll) := fun G hG => by
    simpa [circlesAll] using g.nets G hG Finset.univ
  obtain ⟨hP, -⟩ := g.isClosed_pieces hB hA
  refine (hK _ hB).union hP fun x hx => ?_
  -- pieces away from the point are left aside
  set U := (⋃ i ∈ {i | i ∈ S ∧ x ∉ (g.disc i).carrier}, (g.disc i).carrier)ᶜ with hU
  have hUn : U ∈ 𝓝 x := by
    refine ((Set.toFinite _).isClosed_biUnion fun i _ =>
      (g.disc i).isClosed_carrier).isOpen_compl.mem_nhds fun h => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    exact hi.2 hxi
  obtain ⟨i, hiS, hxA, hxi⟩ := mem_iUnion₂.1 hx
  have hnear : ∀ j ∈ S, ∀ y ∈ U, y ∈ (g.disc j).carrier → x ∈ (g.disc j).carrier :=
    fun j hj y hy hyj => by_contra fun hxj => hy (mem_biUnion (⟨hj, hxj⟩ : j ∈ S ∧ _) hyj)
  have hAeq : ∀ j ∈ S, x ∈ (g.disc j).carrier → A j = A i := fun j hj hxj =>
    hsame j hj i hiS ⟨x, hxj, hxi⟩
  by_cases hopen : ∃ j ∈ S, x ∈ (g.disc j).openPart
  · -- inside a disc it is the net with all circles
    obtain ⟨j, hjS, hxj⟩ := hopen
    have hji := hAeq j hjS ((g.disc j).openPart_subset_carrier hxj)
    refine ((hK (A i) (hA i hiS)).hasStar x (Or.inl hxA)).congr
      (inter_mem hUn ((g.disc j).isOpen_openPart.mem_nhds hxj)) (Subset.antisymm ?_ ?_)
    · rintro y ⟨hy | hy, hyU⟩
      · exact ⟨Or.inr (mem_biUnion hjS ⟨hji.symm ▸ hy,
          (g.disc j).openPart_subset_carrier hyU.2⟩), hyU⟩
      · exact ⟨Or.inl (Or.inr hy), hyU⟩
    · rintro y ⟨(hy | hy) | hy, hyU⟩
      · exact ⟨Or.inl (hbd i hiS hy), hyU⟩
      · exact ⟨Or.inr hy, hyU⟩
      · obtain ⟨l, hl, hyA, hyl⟩ := mem_iUnion₂.1 hy
        rw [hAeq l hl (hnear l hl y hyU.1 hyl)] at hyA
        exact ⟨Or.inl hyA, hyU⟩
  · push Not at hopen
    have hxr : x ∈ (g.disc i).rim :=
      ((g.disc i).openPart_union_rim.symm ▸ hxi).resolve_left (hopen i hiS)
    have honly : ∀ l, x ∈ (g.disc l).rim → l = i := fun l hl => by_contra fun hne =>
      eq_empty_iff_forall_notMem.1 (g.separated _ (hA i hiS) l i hne) x ⟨⟨hxA, hl⟩, hxr⟩
    have honlyS : ∀ l ∈ S, ∀ y ∈ U, y ∈ (g.disc l).carrier → l = i := fun l hl y hy hyl =>
      honly l (((g.disc l).openPart_union_rim.symm ▸ hnear l hl y hy hyl).resolve_left
        (hopen l hl))
    obtain ⟨E, θ, hEc, rfl, hs, hout, hin⟩ := (g.cuts _ (hA i hiS) i).crossing x ⟨hxA, hxr⟩
    by_cases hxb : E.centrePt ∈ B
    · -- on `B` nothing is added
      obtain ⟨E', θ', hEc', hEp', hs', -, -⟩ := (g.cuts _ hB i).crossing _ ⟨hxb, hxr⟩
      have hcen : E'.centre = E.centre := by
        rw [← E'.coord_centrePt, ← E.coord_centrePt, hEp']
        simp only [Disc.coord, hEc', hEc]
      have hr0 : 0 < min E.radius E'.radius := lt_min E.radius_pos E'.radius_pos
      set F := E.shrink _ hr0 (min_le_left _ _) with hF
      have hFeq : F = E'.shrink _ hr0 (min_le_right _ _) := by
        simp only [hF, Disc.shrink, hEc, hEc', hcen]
      have heq := (hs.shrink hr0 (min_le_left _ _)).inter_eq_of_subset (hbd i hiS)
        (hFeq ▸ hs'.shrink hr0 (min_le_right _ _))
      refine ((hK _ hB).hasStar _ (Or.inl hxb)).congr
        (inter_mem hUn (F.isOpen_openPart.mem_nhds F.centrePt_mem_openPart))
        (Subset.antisymm (fun y hy => ⟨Or.inl hy.1, hy.2⟩) ?_)
      rintro y ⟨hy | hy, hyU⟩
      · exact ⟨hy, hyU⟩
      · obtain ⟨l, hl, hyA, hyl⟩ := mem_iUnion₂.1 hy
        rw [honlyS l hl y hyU.1 hyl] at hyA
        exact ⟨Or.inl (heq.subset ⟨hyA, F.openPart_subset_carrier hyU.2⟩).1, hyU⟩
    · -- off it the circle with the inward ray
      obtain ⟨m, η, r₁, hr₁, hr₁E, -, hperp, hη⟩ := exists_star_rim (g.disc i) E hEc hxr
      obtain ⟨r₂, hr₂, hr₂E, hin'⟩ := exists_star_inward hEc hxr hs hout hin
      have h1 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
      have h2 : min r₁ r₂ ≤ E.radius := (min_le_left _ _).trans hr₁E
      obtain ⟨r₃, hr₃, hr₃E, hu⟩ := (hη _ h1 h2 (min_le_left _ _)).exists_union
        (hin' _ h1 h2 (min_le_right _ _)) fun j j' he => hin.ne (by rw [← he]; exact hperp j)
      set V := (B ∪ ⋃ l ∈ ({i}ᶜ : Set (Fin g.n)), (g.disc l).rim)ᶜ
      have hVn : V ∈ 𝓝 E.centrePt := by
        refine ((hcl _ hB).union ((Set.toFinite _).isClosed_biUnion fun l _ =>
          (g.disc l).isClosed_rim)).isOpen_compl.mem_nhds ?_
        rintro (h | h)
        · exact hxb h
        · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
          exact hl (honly l hxl)
      refine ((hu r₃ hr₃ hr₃E le_rfl).hasStar_congr (inter_mem hUn hVn) (Subset.antisymm ?_ ?_) :
        HasStar _ E.centrePt)
      · rintro y ⟨hy | hy, hyU⟩
        · exact ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨i, hy⟩)), hyU⟩
        · exact ⟨Or.inr (mem_biUnion hiS hy), hyU⟩
      · rintro y ⟨(hy | hy) | hy, hyU⟩
        · exact absurd (Or.inl hy) hyU.2
        · obtain ⟨l, hyl⟩ := mem_iUnion.1 hy
          by_cases hli : l = i
          · exact ⟨Or.inl (hli ▸ hyl), hyU⟩
          · exact absurd (Or.inr (mem_iUnion₂.2 ⟨l, hli, hyl⟩)) hyU.2
        · obtain ⟨l, hl, hyA, hyl⟩ := mem_iUnion₂.1 hy
          rw [honlyS l hl y hyU.1 hyl] at hyA hyl
          exact ⟨Or.inr ⟨hyA, hyl⟩, hyU⟩

end

end DefectTQFT.Net.FineCover
