/-
Standard seams chosen in every pair of pants by what the marking is near it.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Reduction
import Canon.Lemmas.BordismPresentation.Markings.Pieces

/-!
# Standardising seams

Every marking has a standard companion with the same curves and points.  The companion is chosen in
such a way that its seams in a pair of pants depend only on the marking in this pair of pants and
on the curves around it.  So markings which agree outside a piece have companions which agree
outside it, and a standard marking is its own companion.

## Main results

* `AdditionalLemmas.Lego.standardise M`: the companion.
* `AdditionalLemmas.Lego.agreeOutside_standardise`
* `AdditionalLemmas.Lego.standardise_of_isStandard`
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X} {P U : Set S}

/-- The curves of a marking which touch a set. -/
def near (M : Marking X) (P : Set S) : Set (Set S) :=
  {c ∈ M.curves | (c ∩ closure P).Nonempty}

/-- A pair of pants is cut off by the curves which touch it. -/
theorem isCutComponent_near (hP : IsPants M P) : IsCutComponent I (near M P) P :=
  isCutComponent_of_subset Subset.rfl (sep_subset _ _) hP fun _ hc hc' =>
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => hc' ⟨hc, h⟩)

/-- The marking `N` has standard seams in the pair of pants `P`, which touches the curves of `D`
with the points `V`. -/
structure IsLender (P : Set S) (D : Set (Set S)) (V : Set S) (N : Marking X) : Prop where
  isPants : IsPants N P
  isStandardPants : IsStandardPants N P
  subset_curves : D ⊆ N.curves
  points_eq : N.points ∩ ⋃₀ D = V

open Classical in
variable (X) in
/-- Standard seams in a pair of pants, chosen by the pair of pants and its distinguished points. -/
def lentSeams (P : Set S) (D : Set (Set S)) (V : Set S) : Set (Set S) :=
  if h : ∃ N : Marking X, IsLender P D V N then seamsIn h.choose.seams P else ∅

/-- The chosen seams are those of a marking. -/
theorem exists_lentSeams_eq (hP : IsPants M P) :
    ∃ N : Marking X, IsLender P (near M P) (M.points ∩ ⋃₀ near M P) N ∧
      lentSeams X P (near M P) (M.points ∩ ⋃₀ near M P) = seamsIn N.seams P := by
  have h : ∃ N : Marking X, IsLender P (near M P) (M.points ∩ ⋃₀ near M P) N := by
    obtain ⟨N, hc, hp, hN⟩ := exists_forall_isStandardPants M
    have hPN : IsPants N P := show IsCutComponent I N.curves P from hc ▸ hP
    exact ⟨N, hPN, hN P hPN, fun c h => hc ▸ h.1, by rw [hp]⟩
  exact ⟨h.choose, h.choose_spec, dif_pos h⟩

open Classical in
/-- The seams of the companion in a pair of pants: standard ones stay. -/
def companionSeams (M : Marking X) (P : Set S) : Set (Set S) :=
  if IsStandardPants M P then seamsIn M.seams P
  else lentSeams X P (near M P) (M.points ∩ ⋃₀ near M P)

/-- A pair of pants with the chosen seams is standard in some chart. -/
theorem exists_companionSeams_eq (hP : IsPants M P) :
    ∃ φ : ℂ → S, IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P ∧
      companionSeams M P = (fun s => φ '' s) '' Planar.standardSeams := by
  by_cases hs : IsStandardPants M P
  · obtain ⟨φ, ⟨hφ, hφs⟩, hφP⟩ := hs
    refine ⟨φ, hφ, hφP, ?_⟩
    rw [companionSeams, if_pos ⟨φ, ⟨hφ, hφs⟩, hφP⟩, ← hφs, hφP]
  obtain ⟨N, hN, he⟩ := exists_lentSeams_eq hP
  have h : Compatible (near M P) P M N := ⟨isCutComponent_near hP, sep_subset _ _,
    hN.subset_curves, fun c hc => by
      have h1 := hN.points_eq
      have h2 : c ⊆ ⋃₀ near M P := subset_sUnion_of_mem hc
      calc c ∩ M.points = c ∩ (M.points ∩ ⋃₀ near M P) := by
            rw [← inter_assoc, inter_eq_left.2 (inter_subset_left.trans h2)]
        _ = c ∩ (N.points ∩ ⋃₀ near M P) := by rw [h1]
        _ = c ∩ N.points := by
            rw [← inter_assoc, inter_eq_left.2 (inter_subset_left.trans h2)]⟩
  obtain ⟨φ, ⟨hφ, hφs⟩, hφP⟩ :=
    isStandardPants_splice_inside h hN.isPants Subset.rfl hN.isStandardPants
  have hdis : ∀ {A : Marking X}, IsPants A P → ∀ c ∈ A.curves, Disjoint c P := fun hA c hc =>
    disjoint_right.2 fun x hx hxc => (mem_region.1 (subset_region hA hx)).2 c hc hxc
  have hnot : ∀ {A : Marking X}, IsPants A P → ∀ c ∈ A.curves, ¬ c ⊆ P := fun {A} hA c hc hs => by
    obtain ⟨p, hp⟩ := curve_nonempty A hc
    exact disjoint_left.1 (hdis hA c hc) hp (hs hp)
  have hpt : ∀ {A : Marking X}, IsPants A P → ∀ x ∈ A.points, x ∉ P := fun {A} hA x hx hxP => by
    obtain ⟨c, hc, hxc⟩ := A.points_subset hx
    exact disjoint_left.1 (hdis hA c hc) hxc hxP
  have hcur : (splice h).curves = M.curves := by
    show {c ∈ M.curves | ¬ c ⊆ P} ∪ {c ∈ N.curves | c ⊆ P} = M.curves
    ext c
    exact ⟨fun hc => hc.elim And.left fun hc => absurd hc.2 (hnot hN.isPants c hc.1),
      fun hc => Or.inl ⟨hc, hnot hP c hc⟩⟩
  have hpts : (splice h).points = M.points := by
    show (M.points \ P) ∪ (N.points ∩ P) = M.points
    ext x
    exact ⟨fun hx => hx.elim And.left fun hx => absurd hx.2 (hpt hN.isPants x hx.1),
      fun hx => Or.inl ⟨hx, hpt hP x hx⟩⟩
  refine ⟨φ, hcur ▸ hpts ▸ hφ, hφP, ?_⟩
  rw [companionSeams, if_neg hs, he, ← hφs, hφP]
  exact (Compatible.seamsIn_inside Subset.rfl).symm

/-- Seams given in every pair of pants by a chart are those of a marking. -/
theorem exists_of_charts (M : Marking X) (G : Set S → Set (Set S))
    (hG : ∀ P, IsPants M P → ∃ φ : ℂ → S,
      IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ ∧
        φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P ∧
        G P = (fun s => φ '' s) '' Planar.standardSeams) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧
      ∀ P, IsPants M P → seamsIn N.seams P = G P := by
  choose φ hφ hφP hs using hG
  have hseam := fun P (h : IsPants M P) s (hsT : s ∈ Planar.standardSeams) =>
    chart_seam (hφ P h) (hφP P h) Planar.isPantsSeams_standardSeams hsT
  have hkey : ∀ P, IsPants M P → seamsIn (⋃ (Q) (_ : IsPants M Q), G Q) P = G P := by
    intro P h
    refine Subset.antisymm ?_ ?_
    · rintro A ⟨hA, x, hxA, hxP⟩
      obtain ⟨Q, hQ, hAQ⟩ := mem_iUnion₂.1 hA
      suffices e : Q = P from e ▸ hAQ
      obtain ⟨s, hsT, rfl⟩ := (hs Q hQ) ▸ hAQ
      rcases (hseam Q hQ s hsT).1 hxA with hxQ | hxV
      · exact (eq_or_disjoint h hQ).resolve_right fun hd => disjoint_left.1 hd hxQ hxP
      · exact absurd (subset_region h hxP) (notMem_region_of_mem_vertices M hxV)
    · intro A hA
      obtain ⟨s, hsT, rfl⟩ := (hs P h) ▸ hA
      exact ⟨mem_iUnion₂.2 ⟨P, h, hA⟩, (hseam P h s hsT).2.2⟩
  refine ⟨{ M with
    seams := ⋃ (P) (_ : IsPants M P), G P
    exists_pants := fun x hx => ?_
    seam_meets := fun A hA => ?_ }, rfl, rfl, hkey⟩
  · obtain ⟨P, h, hxP⟩ := exists_isPants_mem M (show x ∈ region I M.curves from hx)
    exact ⟨φ P h, _, hφ P h, (hφP P h).symm ▸ hxP, Planar.isPantsSeams_standardSeams,
      by rw [hφP P h, hkey P h, hs P h]⟩
  · obtain ⟨P, h, hAP⟩ := mem_iUnion₂.1 hA
    obtain ⟨s, hsT, rfl⟩ := (hs P h) ▸ hAP
    obtain ⟨y, hy, hyP⟩ := (hseam P h s hsT).2.2
    exact ⟨y, hy, subset_region h hyP⟩

/-- The companions exist. -/
theorem exists_companion (M : Marking X) : ∃ N : Marking X, N.curves = M.curves ∧
    N.points = M.points ∧ ∀ P, IsPants M P → seamsIn N.seams P = companionSeams M P :=
  exists_of_charts M (companionSeams M) fun _ hP => exists_companionSeams_eq hP

/-- **The standard companion** of a marking. -/
def standardise (M : Marking X) : Marking X :=
  (exists_companion M).choose

/-- The companion has the same curves. -/
theorem standardise_curves (M : Marking X) : (standardise M).curves = M.curves :=
  (exists_companion M).choose_spec.1

/-- The companion has the same points. -/
theorem standardise_points (M : Marking X) : (standardise M).points = M.points :=
  (exists_companion M).choose_spec.2.1

/-- The seams of the companion. -/
theorem seamsIn_standardise (hP : IsPants M P) :
    seamsIn (standardise M).seams P = companionSeams M P :=
  (exists_companion M).choose_spec.2.2 P hP

/-- The companion is standard. -/
theorem isStandard_standardise (M : Marking X) : (standardise M).IsStandard := by
  refine isStandard_iff.2 fun P hP => ?_
  have hPM : IsPants M P := show IsCutComponent I M.curves P from standardise_curves M ▸ hP
  obtain ⟨φ, hφ, hφP, hs⟩ := exists_companionSeams_eq hPM
  refine ⟨φ, ⟨?_, ?_⟩, hφP⟩
  · rw [standardise_curves, standardise_points]
    exact hφ
  · rw [hφP, seamsIn_standardise hPM, hs]

/-- A standard marking is its own companion. -/
theorem standardise_of_isStandard (hM : M.IsStandard) : standardise M = M :=
  (eq_of_seamsIn_eq (standardise_curves M) (standardise_points M) fun P hP => by
    rw [seamsIn_standardise hP, companionSeams, if_pos (isStandard_iff.1 hM P hP)]).symm

/-- A curve which touches a pair of pants outside an adapted set is not inside that set. -/
theorem not_subset_of_near (hU : M.IsAdapted U) (hPU : Disjoint P U) {c : Set S}
    (hc : c ∈ near M P) : ¬ c ⊆ U := fun hcU => by
  obtain ⟨x, hxc, hx⟩ := hc.2
  obtain ⟨z, hzU, hzP⟩ := mem_closure_iff_nhds.1 hx U ((isOpen_of_isAdapted hU).mem_nhds (hcU hxc))
  exact disjoint_left.1 hPU hzP hzU

/-- Outside a piece the seams of the companion depend on the marking there only. -/
theorem companionSeams_eq_of_agreeOutside (h : Marking.AgreeOutside U M N) (hP : IsPants M P)
    (hPU : Disjoint P U) : companionSeams M P = companionSeams N P := by
  have hiff := isStandardPants_iff_of_agreeOutside h hPU
  have hPN : IsPants N P := hiff.1.1 hP
  have hst : IsStandardPants M P ↔ IsStandardPants N P :=
    ⟨fun hs => (hiff.2.1 ⟨hP, hs⟩).2, fun hs => (hiff.2.2 ⟨hPN, hs⟩).2⟩
  have key : ∀ {A B : Marking X}, Marking.AgreeOutside U A B → near A P ⊆ near B P := fun hAB c hc =>
    ⟨((Set.ext_iff.1 hAB.2.2.1 c).1 ⟨hc.1, not_subset_of_near hAB.1 hPU hc⟩).1, hc.2⟩
  have hnear : near M P = near N P := (key h).antisymm (key (agreeOutside_symm h))
  have hpt : M.points ∩ ⋃₀ near M P = N.points ∩ ⋃₀ near N P := by
    rw [← hnear]
    ext x
    refine and_congr_left fun ⟨c, hc, hxc⟩ => ?_
    have hx : x ∉ U := fun hxU => disjoint_left.1 ((curve_subset_or_disjoint h.1 hc.1).resolve_left
      (not_subset_of_near h.1 hPU hc)) hxc hxU
    exact ⟨fun hx' => ((Set.ext_iff.1 h.2.2.2.1 x).1 ⟨hx', hx⟩).1,
      fun hx' => ((Set.ext_iff.1 h.2.2.2.1 x).2 ⟨hx', hx⟩).1⟩
  have hseams : seamsIn M.seams P = seamsIn N.seams P :=
    (insideEq_of_agreeOutside h hP.isAdapted hPN.isAdapted hPU.symm).2.2
  by_cases hs : IsStandardPants M P
  · rw [companionSeams, companionSeams, if_pos hs, if_pos (hst.1 hs), hseams]
  · rw [companionSeams, companionSeams, if_neg hs, if_neg (mt hst.2 hs), hpt, hnear]

/-- **Locality.**  Markings which agree outside a piece have companions which agree outside it. -/
theorem agreeOutside_standardise (h : Marking.AgreeOutside U M N) :
    Marking.AgreeOutside U (standardise M) (standardise N) := by
  have had : ∀ {A : Marking X}, A.IsAdapted U → (standardise A).IsAdapted U :=
    fun {A} ⟨D, hD, hU⟩ => ⟨D, (standardise_curves A).symm ▸ hD, hU⟩
  have key : ∀ {A B : Marking X}, Marking.AgreeOutside U A B →
      (standardise A).seams \ seamsIn (standardise A).seams U ⊆
        (standardise B).seams \ seamsIn (standardise B).seams U := by
    rintro A B hAB G ⟨hG, hGU⟩
    obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam _ hG
    have hPA : IsPants A P := show IsCutComponent I A.curves P from standardise_curves A ▸ hP
    have hPU : Disjoint P U := (hPA.subset_or_disjoint hAB.1).resolve_left fun hs =>
      hGU ⟨hG, hne.mono (inter_subset_inter_right G hs)⟩
    have hPB : IsPants B P := (isStandardPants_iff_of_agreeOutside hAB hPU).1.1 hPA
    have hG' : G ∈ seamsIn (standardise B).seams P := by
      rw [seamsIn_standardise hPB, ← companionSeams_eq_of_agreeOutside hAB hPA hPU,
        ← seamsIn_standardise hPA]
      exact ⟨hG, hne⟩
    exact ⟨hG'.1, fun h' => hGU ⟨hG, h'.2⟩⟩
  refine ⟨had h.1, had h.2.1, ?_, ?_, (key h).antisymm (key (agreeOutside_symm h))⟩
  · rw [standardise_curves, standardise_curves]
    exact h.2.2.1
  · rw [standardise_points, standardise_points]
    exact h.2.2.2.1

end AdditionalLemmas.Lego
