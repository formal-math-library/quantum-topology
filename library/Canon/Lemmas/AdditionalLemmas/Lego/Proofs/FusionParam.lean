/-
Fusions in a surface of type `(0, 4)`, read in a parametrisation with a given outer circle.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Fusion
import Canon.BordismPresentation.GenusZero.Witnesses.FusionTurn
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.Normalise
import Canon.Lemmas.BordismPresentation.Markings.VertexDisc
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FusionOrbit
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartChange
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartModels
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.WithoutCuts

/-!
# Fusions and parametrisations

A fusion of a surface of type `(0, 4)` is read in a chart by the standard four-holed sphere.  Turns
of that sphere exchange the two markings of the fusion, up to isotopy, and bring every circle
outside.  So in a parametrisation of the surface by the model disc with three holes, with any
boundary circle outside, the fusion is the rotation between the two bracketings of three letters.

## Main definition

* `AdditionalLemmas.Lego.HasClasses`: the classes of the markings of the two bracketings.

## Main results

* `AdditionalLemmas.Lego.isParam_of_isPieceChart`: charts of the interior are parametrisations.
* `AdditionalLemmas.Lego.exists_isParam_of_isFusionMove`: fusions with a given outer circle.
-/

open scoped Manifold ContDiff
open Set Metric Surface.Planar BordismPresentation BordismPresentation.GenusZero
open Surface hiding holeCentre
open FurtherTheorems.MaximalMarkings (IsRowDisc isPieceChart_changeModel exists_chartChange
  isCutComponent_empty_iff circle_spec)

noncomputable section

namespace AdditionalLemmas.Lego

/-! ### The model with three holes -/

/-- The closed disc with holes is the closure of the open one. -/
theorem closure_openHoledDisc {R : ℝ} {a : Finset ℂ} (h : IsRowDisc R a) :
    closure (openHoledDisc R a) = holedDisc R a := by
  refine (closure_minimal (openHoledDisc_subset R a)
    (isCompact_holedDisc R a).isClosed).antisymm fun z hz => ?_
  have h1 := closure_subtype.1 (h.dense_openHoledDisc ⟨z, hz⟩)
  rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right (openHoledDisc_subset R a)] at h1

/-- The standard four-holed sphere is a disc with a row of holes. -/
theorem isRowDisc_fourHoles : IsRowDisc 4 fourHoles := by
  refine ⟨by norm_num, fun z hz => ?_, fun z hz w hw h => ?_⟩
  · simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num
  · simp only [fourHoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h
      | norm_num [dist_eq_norm]

/-- The model disc is a disc with a row of holes. -/
theorem isRowDisc_model {k : ℕ} (hk : 2 ≤ k) : IsRowDisc (nodeRadius k) (holeCentres k) := by
  refine ⟨?_, fun z hz => ?_, fun z hz w hw h => ?_⟩
  · linarith [norm_holeCentre_add_lt hk (by omega : 0 < k), norm_nonneg (holeCentre k 0)]
  · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hz
    exact ⟨Complex.ofReal_im _, norm_holeCentre_add_lt hk hi⟩
  · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hz
    obtain ⟨j, hj, rfl⟩ := mem_holeCentres.1 hw
    rw [dist_eq_norm]
    linarith [two_le_norm_holeCentre_sub (k := k) (fun e : i = j => h (by rw [e]))]

/-- The four-holed sphere of three single holes is the open model. -/
theorem fourRegion_three : fourRegion 3 0 1 1 1 = modelRegion 3 := by
  ext z
  rw [mem_modelRegion]
  simp only [fourRegion, nodeRadius_one, Set.mem_sdiff, mem_ball, mem_union, mem_closedBall,
    not_or, not_le, dist_eq_norm, ← holeCentre_eq_nodeCentre]
  rw [show 1 + 1 + 1 = 3 from rfl, nodeCentre_self, sub_zero]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => ⟨⟨h 0 (by omega), h 1 (by omega)⟩,
    h 2 (by omega)⟩⟩
  interval_cases i
  exacts [h.1.1, h.1.2, h.2]

variable {G G' : ℂ ≃ₜ ℂ}

section FusionPair

variable (hG : IsFusionPair 3 0 1 1 1 G G')
include hG

/-- The fusion pair carries the open four-holed sphere to the open model. -/
theorem apply_mem_modelRegion (z : ℂ) : G z ∈ modelRegion 3 ↔ z ∈ openHoledDisc 4 fourHoles :=
  fourRegion_three ▸ hG.mem_fourRegion z

/-- It carries the closed four-holed sphere to the closed model. -/
theorem apply_mem_modelDisc (z : ℂ) : G z ∈ modelDisc 3 ↔ z ∈ holedDisc 4 fourHoles := by
  have h : G '' openHoledDisc 4 fourHoles = modelRegion 3 := by
    ext w
    obtain ⟨z, rfl⟩ := G.surjective w
    rw [G.injective.mem_set_image, apply_mem_modelRegion hG]
  rw [modelDisc, ← closure_openHoledDisc (isRowDisc_model (by omega)), ← modelRegion, ← h,
    ← G.image_closure, G.injective.mem_set_image, closure_openHoledDisc isRowDisc_fourHoles]

/-- It carries circles to circles. -/
theorem image_mem_modelCircles {C : Set ℂ} (hC : C ∈ circles 4 fourHoles) :
    G '' C ∈ modelCircles 3 := by
  have h := hG.mem_circles C hC
  simp only [fourCircles, nodeRadius_one, ← holeCentre_eq_nodeCentre, mem_insert_iff,
    mem_singleton_iff] at h
  rw [show 1 + 1 + 1 = 3 from rfl, nodeCentre_self] at h
  rcases h with h | h | h | h
  exacts [mem_modelCircles.2 (.inl h), mem_modelCircles.2 (.inr ⟨0, by omega, h⟩),
    mem_modelCircles.2 (.inr ⟨1, by omega, h⟩), mem_modelCircles.2 (.inr ⟨2, by omega, h⟩)]

/-- The circles of the model come from circles. -/
theorem symm_image_mem_circles {K : Set ℂ} (hK : K ∈ modelCircles 3) :
    G.symm '' K ∈ circles 4 fourHoles := by
  obtain ⟨he, hd⟩ := modelDisc_eq 3 (by omega)
  obtain ⟨x, hx⟩ : K.Nonempty := by
    rcases mem_modelCircles.1 hK with rfl | ⟨i, -, rfl⟩
    exacts [NormedSpace.sphere_nonempty.2 (nodeRadius_pos (by omega)).le,
      NormedSpace.sphere_nonempty.2 (by norm_num)]
  obtain ⟨z, rfl⟩ := G.surjective x
  obtain ⟨C, hC, hz⟩ := exists_circle_of_notMem_open
    ((apply_mem_modelDisc hG z).1 (circle_subset_modelDisc (by omega) hK hx))
    fun h => disjoint_left.1 hd ((apply_mem_modelRegion hG z).2 h) ⟨K, hK, hx⟩
  have h : G '' C = K := by
    by_contra h
    exact disjoint_left.1 (disjoint_modelCircles (by omega) (image_mem_modelCircles hG hC) hK h)
      (mem_image_of_mem G hz) hx
  rwa [← h, ← image_comp, G.symm_comp_self, image_id]

/-- The lowest points of the circles of the model come from such points. -/
theorem mapsTo_symm_vertices : MapsTo G.symm (modelVertices 3) (vertices 4 fourHoles) := by
  have h1 : G '' vertices 4 fourHoles ⊆ modelVertices 3 := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hG.mapsTo_vertices hz
    simp only [fourPoints, nodeRadius_one, ← holeCentre_eq_nodeCentre, mem_insert_iff,
      mem_singleton_iff] at h
    rw [show 1 + 1 + 1 = 3 from rfl, nodeCentre_self, zero_sub, ← neg_mul] at h
    have h2 {i : ℕ} (hi : i < 3) (h : G z = holeCentre 3 i - (1 / 2 : ℝ) * Complex.I) :
        G z ∈ modelVertices 3 :=
      .inr ⟨_, mem_holeCentres.2 ⟨i, hi, rfl⟩, by rw [h]; push_cast; ring⟩
    rcases h with h | h | h | h
    exacts [.inl h, h2 (by omega) h, h2 (by omega) h, h2 (by omega) h]
  have h2 : (modelVertices 3).ncard ≤ (G '' vertices 4 fourHoles).ncard := by
    rw [ncard_image_of_injective _ G.injective, FusionWitness.vertices_eq,
      ncard_range_of_injective vertex_injective, Nat.card_fin]
    refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_image_le
      (Finset.finite_toSet _)).trans ?_))
    rw [ncard_coe_finset, card_holeCentres]
  have h3 := eq_of_subset_of_ncard_le h1 h2 (((Finset.finite_toSet _).image _).insert _)
  intro v hv
  obtain ⟨z, hz, rfl⟩ := h3.superset hv
  rwa [G.symm_apply_apply]

/-- The outer circle goes to the outer circle. -/
theorem image_outer : G '' sphere 0 4 = sphere 0 (nodeRadius 3) := by
  rcases mem_modelCircles.1 (image_mem_modelCircles hG (mem_insert _ _)) with h | ⟨i, hi, h⟩
  · exact h
  · have h1 := congrArg Jordan.inside h
    rw [Jordan.inside_image, inside_round 0 (by norm_num), inside_round _ (by norm_num)] at h1
    obtain ⟨z, hz⟩ : (openHoledDisc 4 fourHoles).Nonempty :=
      ⟨fusionPoint, FusionWitness.inner_eq ▸ FusionWitness.fusionCurve_subset_inner
        FusionWitness.fusionPoint_mem⟩
    have h2 := mem_ball_iff_norm.1 (h1.subset (mem_image_of_mem G hz.1))
    exact absurd ((mem_modelRegion.1 ((apply_mem_modelRegion hG z).2 hz)).2 i hi) h2.not_gt

end FusionPair

/-! ### Charts of the interior -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k n : ℕ} {Φ φ ψ : ℂ → S} {V : Set S}

/-- A parametrisation is a chart of the interior. -/
theorem isPieceChart_of_isParam (hS : IsOfType S 0 n 0) (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    (hV : X.markedPoints ⊆ V) : IsPieceChart X ∅ V (nodeRadius k) (holeCentres k) Φ := by
  refine ⟨hΦ.continuousOn, hΦ.injOn.mono modelRegion_subset_modelDisc,
    (isCutComponent_empty_iff X hS).2 ?_, hΦ.preserves, fun C hC =>
      ⟨hΦ.injOn.mono (circle_subset_modelDisc hk hC), .inr (hΦ.isBoundaryCircle hk hC)⟩,
    hΦ.mapsTo_vertices.mono_right hV⟩
  ext x
  rw [← ModelWithCorners.compl_boundary]
  obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.superset (mem_univ x)
  rw [mem_compl_iff, hΦ.apply_mem_boundary_iff hk hz, not_not]
  exact ⟨fun ⟨w, hw, e⟩ => hΦ.injOn (modelRegion_subset_modelDisc hw) hz e ▸ hw,
    fun h => mem_image_of_mem Φ h⟩

/-- **Charts of the interior by the model are parametrisations.** -/
theorem isParam_of_isPieceChart (hS : IsOfType S 0 n 0) (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    (hψ : IsPieceChart X ∅ V (nodeRadius k) (holeCentres k) ψ) (hV : X.markedPoints ⊆ V)
    (hV' : V ∩ I.boundary S ⊆ X.markedPoints) : IsParam X k ψ := by
  have hΦ' := isPieceChart_of_isParam hS hΦ hk hV
  obtain ⟨ρ, -, hρ, hρo, he⟩ := exists_chartChange (isRowDisc_model hk) (isRowDisc_model hk) hΦ' hψ
    (((isCutComponent_empty_iff X hS).1 hΦ'.2.2.1).trans
      ((isCutComponent_empty_iff X hS).1 hψ.2.2.1).symm)
  obtain ⟨hd, hdd⟩ := modelDisc_eq k hk
  have hb {z : ℂ} (hz : z ∈ modelDisc k) : ψ z ∈ I.boundary S ↔ z ∉ modelRegion k := by
    rw [← he hz, Function.comp_apply, hΦ.apply_mem_boundary_iff hk (hρ.mapsTo hz), not_iff_not]
    refine ⟨fun h => ?_, fun h => hρo.mapsTo h⟩
    obtain ⟨w, hw, e⟩ := hρo.surjOn h
    exact hρ.injOn (modelRegion_subset_modelDisc hw) hz e ▸ hw
  have hu : ψ '' modelDisc k = univ := by
    rw [← hΦ.image_eq]
    refine (EqOn.image_eq he).symm.trans ((image_comp _ _ _).trans (congrArg _ hρ.image_eq))
  have hc {z : ℂ} (hz : z ∈ modelDisc k) : z ∉ modelRegion k ↔ z ∈ ⋃₀ modelCircles k :=
    ⟨(hd.subset hz).resolve_left, fun h h' => disjoint_left.1 hdd h' h⟩
  refine ⟨hψ.1, (hΦ.injOn.comp hρ.injOn hρ.mapsTo).congr he, hu, hψ.2.2.2.1, ?_, fun v hv =>
    hV' ⟨hψ.2.2.2.2.2 hv, ?_⟩⟩
  · ext x
    obtain ⟨z, hz, rfl⟩ := hu.superset (mem_univ x)
    rw [hb hz, hc hz]
    exact ⟨fun h => mem_image_of_mem ψ h, fun ⟨w, hw, e⟩ =>
      (hΦ.injOn.comp hρ.injOn hρ.mapsTo).congr he (hd.superset (.inr hw)) hz e ▸ hw⟩
  · have h := isRowDisc_model hk
    exact (hb (FurtherTheory.vertices_subset_holedDisc h.mem h.half_lt hv)).2
      (FurtherTheory.vertex_bounds h.mem h.half_lt hv).2.2

/-! ### Markings drawn in a chart -/

/-- The marking `M` consists of one curve, one point and some seams drawn in the plane. -/
def IsDrawn (M : Marking X) (φ : ℂ → S) (C : Set ℂ) (p : ℂ) (𝒜 : Set (Set ℂ)) : Prop :=
  M.curves = {φ '' C} ∧ M.points = {φ p} ∧ M.seams = (fun A => φ '' A) '' 𝒜

omit [T2Space S] in
/-- Drawings in a composite. -/
theorem isDrawn_comp {M : Marking X} {C : Set ℂ} {p : ℂ} {𝒜 : Set (Set ℂ)} (r : ℂ → ℂ) :
    IsDrawn M (φ ∘ r) C p 𝒜 ↔ IsDrawn M φ (r '' C) (r p) ((fun A => r '' A) '' 𝒜) := by
  simp only [IsDrawn, image_image, Function.comp_apply]

/-- The bracketing `(ab)c`. -/
def leftTree : Bracketing Unit :=
  .join (.join (.leaf ()) (.leaf ())) (.leaf ())

/-- The bracketing `a(bc)`. -/
def rightTree : Bracketing Unit :=
  .join (.leaf ()) (.join (.leaf ()) (.leaf ()))

variable {G G' : ℂ ≃ₜ ℂ} {M N A B : Marking X}

omit [T2Space S] in
/-- A bracketing with one curve. -/
theorem isTreeMarking_iff_isDrawn {t : Bracketing Unit} {C : Set ℂ} {p : ℂ} {𝒜 : Set (Set ℂ)}
    (h1 : treeCircles t = {G '' C}) (h2 : treePoints t = {G p})
    (h3 : treeSeams t = (fun A => G '' A) '' 𝒜) :
    IsTreeMarking X (φ ∘ G.symm) t M ↔ IsDrawn M φ C p 𝒜 := by
  have h : IsTreeMarking X (φ ∘ G.symm) t M ↔
      IsDrawn M (φ ∘ G.symm) (G '' C) (G p) ((fun A => G '' A) '' 𝒜) := by
    refine ⟨fun h => ⟨?_, ?_, h3 ▸ h.seams_eq⟩, fun h => ⟨?_, ?_, h3 ▸ h.2.2⟩⟩
    · rw [h.curves_eq, h1, image_singleton]
    · rw [h.points_eq, h2, image_singleton]
    · rw [h.1, h1, image_singleton]
    · rw [h.2.1, h2, image_singleton]
  rw [h, ← isDrawn_comp, Function.comp_assoc, G.symm_comp_self, Function.comp_id]

omit [T2Space S] in
/-- The marking of `(ab)c` is the standard marking of the four-holed sphere. -/
theorem isTreeMarking_leftTree_iff (hG : IsFusionPair 3 0 1 1 1 G G') :
    IsTreeMarking X (φ ∘ G.symm) leftTree M ↔
      IsDrawn M φ fusionCurve fusionPoint fusionSeams := by
  have hp : pieces 0 leftTree = [(0, 2, 1), (0, 1, 1)] := rfl
  have hs : size leftTree = 3 := rfl
  refine isTreeMarking_iff_isDrawn ?_ ?_ ?_
  · rw [hG.curve, treeCircles, hp, hs]
    simp
  · rw [hG.point, treePoints, hp, hs]
    simp
  · rw [hG.seams, treeSeams, hp, hs]
    simp

omit [T2Space S] in
/-- The marking of `a(bc)` is its mirror image. -/
theorem isTreeMarking_rightTree_iff (hG : IsFusionPair 3 0 1 1 1 G G') :
    IsTreeMarking X (φ ∘ G'.symm) rightTree M ↔
      IsDrawn M φ (mirror '' fusionCurve) (mirror fusionPoint)
        ((fun A => mirror '' A) '' fusionSeams) := by
  have hp : pieces 0 rightTree = [(0, 1, 2), (1, 1, 1)] := rfl
  have hs : size rightTree = 3 := rfl
  refine isTreeMarking_iff_isDrawn ?_ ?_ ?_
  · rw [hG.mirror_curve, treeCircles, hp, hs]
    simp
  · rw [hG.mirror_point, treePoints, hp, hs]
    simp
  · rw [image_image, hG.mirror_seams, treeSeams, hp, hs]
    simp

/-- The second map of the pair gives the same classes. -/
theorem toClass_eq_of_isFusionPair (hG : IsFusionPair 3 0 1 1 1 G G')
    (hφ : IsParam X 3 (φ ∘ G.symm)) {t : Bracketing Unit} (ht : size t = 3)
    (hA : IsTreeMarking X (φ ∘ G'.symm) t A) (hB : IsTreeMarking X (φ ∘ G.symm) t B) :
    A.toClass = B.toClass := by
  have h := (modelIsotopic_fusion hG le_rfl le_rfl le_rfl (fourRegion_three ▸ Subset.rfl)).1
  refine toClass_eq_of_modelIsotopic hφ .one h ht (?_ : IsTreeMarking X _ t A) hB
  convert hA using 1
  funext z
  simp

variable (X) in
/-- The markings of `(ab)c` and of `a(bc)` in a parametrisation have the classes `a` and `b`. -/
def HasClasses (Ψ : ℂ → S) (a b : MarkingClass X) : Prop :=
  (∀ A : Marking X, IsTreeMarking X Ψ leftTree A → A.toClass = a) ∧
    ∀ B : Marking X, IsTreeMarking X Ψ rightTree B → B.toClass = b

/-- **The turn exchanges the two classes.** -/
theorem HasClasses.turn {a b : MarkingClass X} {r : ℂ → ℂ} {g : ℂ ≃ₜ ℂ}
    (hG : IsFusionPair 3 0 1 1 1 G G') (hφ : IsParam X 3 (φ ∘ G.symm))
    (hφ' : IsParam X 3 ((φ ∘ r) ∘ G.symm)) (h : HasClasses X (φ ∘ G.symm) a b)
    (hrc : r '' fusionCurve = mirror '' fusionCurve) (hrp : r fusionPoint = mirror fusionPoint)
    (hrs : (fun s => r '' s) '' fusionSeams = (fun s => mirror '' s) '' fusionSeams)
    (hg : Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 4 fourHoles)ᶜ) g 1)
    (hgc : g '' fusionCurve = r '' (mirror '' fusionCurve))
    (hgp : g fusionPoint = r (mirror fusionPoint))
    (hgs : (fun s => g '' s) '' fusionSeams = (fun s => r '' (mirror '' s)) '' fusionSeams) :
    HasClasses X ((φ ∘ r) ∘ G.symm) b a := by
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rw [isTreeMarking_leftTree_iff hG, isDrawn_comp, hrc, hrp, hrs,
      ← isTreeMarking_rightTree_iff hG] at hA
    obtain ⟨B, hB, -⟩ := exists_isTreeMarking hφ (rfl : size rightTree = 3) (by omega)
    exact (toClass_eq_of_isFusionPair hG hφ rfl hA hB).trans (h.2 B hB)
  · obtain ⟨-, hm, -⟩ := modelIsotopic_fusion hG le_rfl le_rfl le_rfl
      (fourRegion_three ▸ Subset.rfl)
    obtain ⟨B', hB', -⟩ := exists_isTreeMarking (hφ'.comp_modelHomeo hm)
      (rfl : size rightTree = 3) (by omega)
    have e : ((φ ∘ r) ∘ G.symm) ∘ (G'.symm.trans G) = (φ ∘ r) ∘ G'.symm := by
      funext z
      simp
    rw [e] at hB'
    rw [← toClass_eq_of_isFusionPair hG hφ' rfl hB' hB]
    rw [isTreeMarking_rightTree_iff hG, isDrawn_comp, ← hgc, ← hgp,
      image_image (fun A => r '' A), ← hgs, ← isDrawn_comp, ← isTreeMarking_leftTree_iff hG] at hB'
    obtain ⟨A, hA, -⟩ := exists_isTreeMarking hφ (rfl : size leftTree = 3) (by omega)
    refine (toClass_eq_of_modelIsotopic hφ .one (g := G * g * G⁻¹) ?_ rfl ?_ hA).trans (h.1 A hA)
    · have h1 := Markings.isotopicThrough_conj hg G
      have h2 : G '' (openHoledDisc 4 fourHoles)ᶜ = (modelRegion 3)ᶜ := by
        ext w
        obtain ⟨z, rfl⟩ := G.surjective w
        rw [G.injective.mem_set_image, mem_compl_iff, mem_compl_iff, apply_mem_modelRegion hG]
      rw [h2] at h1
      simpa [ModelIsotopic] using h1
    · convert hB' using 1
      funext z
      exact congrArg φ (G.symm_apply_apply _)

/-- There are two bracketings of three letters. -/
theorem eq_leftTree_or_eq_rightTree {t : Bracketing Unit} (ht : size t = 3) :
    t = leftTree ∨ t = rightTree := by
  have h1 : ∀ u : Bracketing Unit, size u = 1 → u = .leaf () := by
    rintro (a | ⟨l, r⟩) h
    · rfl
    · have := one_le_size l
      have := one_le_size r
      rw [size_join] at h
      omega
  have h2 : ∀ u : Bracketing Unit, size u = 2 → u = .join (.leaf ()) (.leaf ()) := by
    rintro (a | ⟨l, r⟩) h
    · exact absurd h (by rw [size_leaf]; omega)
    · have := one_le_size l
      have := one_le_size r
      rw [size_join] at h
      rw [h1 l (by omega), h1 r (by omega)]
  rcases t with a | ⟨l, r⟩
  · exact absurd ht (by rw [size_leaf]; omega)
  · have := one_le_size l
    have := one_le_size r
    rw [size_join] at ht
    rcases (by omega : size l = 2 ∨ size l = 1) with h | h
    · rw [h2 l h, h1 r (by omega)]
      exact .inl rfl
    · rw [h1 l h, h2 r (by omega)]
      exact .inr rfl

variable [FiniteDimensional ℝ E]

/-- A fusion in a surface of type `(0, 4)` exchanges the two markings drawn in a chart. -/
theorem exists_isDrawn_of_isFusionMove (hS : IsOfType S 0 4 0) (hΦ : IsParam X 3 Φ)
    (hM : M.IsStandard) (h : M.IsFusionMove N) :
    ∃ φ : ℂ → S, IsPieceChart X ∅ (M.points ∪ X.markedPoints) 4 fourHoles φ ∧
      IsDrawn M φ fusionCurve fusionPoint fusionSeams ∧
      IsDrawn N φ (mirror '' fusionCurve) (mirror fusionPoint)
        ((fun A => mirror '' A) '' fusionSeams) := by
  obtain ⟨c, hc, φ, hφ, hφc, hφp, hφs, hNc, hNp, hNs⟩ := h
  obtain ⟨Ψ, t, -, ht, -, hT⟩ := exists_isTreeMarking_of_isStandard hΦ (by omega) hM
  have h1 : M.curves.Subsingleton := by
    rw [hT.curves_eq]
    refine Subsingleton.image ?_ _
    rcases eq_leftTree_or_eq_rightTree ht with rfl | rfl
    · rw [treeCircles, show pieces 0 leftTree = [(0, 2, 1), (0, 1, 1)] from rfl]
      simp
    · rw [treeCircles, show pieces 0 rightTree = [(0, 1, 2), (1, 1, 1)] from rfl]
      simp
  have h2 : M.curves = {c} := h1.eq_singleton_of_mem hc
  have h3 : M.curves \ {c} = ∅ := by rw [h2, sdiff_self]
  rw [h3] at hφ hNc
  have hp : M.points = {φ fusionPoint} := by
    obtain ⟨q, -, hq⟩ := M.existsUnique_point c hc
    have h4 : ∀ x ∈ M.points, x ∈ c := fun x hx => by
      simpa [h2] using M.points_subset hx
    exact eq_singleton_iff_unique_mem.2 ⟨hφp, fun x hx =>
      (hq x ⟨hx, h4 x hx⟩).trans (hq _ ⟨hφp, h4 _ hφp⟩).symm⟩
  have hs : seamsIn M.seams (φ '' openHoledDisc 4 fourHoles) = M.seams := by
    rw [(isCutComponent_empty_iff X hS).1 hφ.2.2.1, seamsIn_interior]
  refine ⟨φ, hφ, ⟨h2.trans (congrArg _ hφc.symm), hp, hs ▸ hφs⟩, ?_, ?_, ?_⟩
  · rw [hNc, insert_empty_eq]
  · rw [hNp, hp, sdiff_eq_empty.2 (singleton_subset_iff.2 (hφc ▸ mem_image_of_mem φ
      FusionWitness.fusionPoint_mem)), insert_empty_eq]
  · rw [hNs, hs, sdiff_self, image_image, empty_union]

/-- **Fusions in a surface of type `(0, 4)`.**  In some parametrisation with a given outer circle
the two markings are those of the two bracketings of three letters, up to isotopy. -/
theorem exists_isParam_of_isFusionMove (hS : IsOfType S 0 4 0) (hΦ : IsParam X 3 Φ)
    (hM : M.IsStandard) (h : M.IsFusionMove N) :
    ∃ Ψ : ℂ → S, IsParam X 3 Ψ ∧ Ψ '' sphere 0 (nodeRadius 3) = Φ '' sphere 0 (nodeRadius 3) ∧
      (HasClasses X Ψ M.toClass N.toClass ∨ HasClasses X Ψ N.toClass M.toClass) := by
  obtain ⟨φ, hφ, hMφ, hNφ⟩ := exists_isDrawn_of_isFusionMove hS hΦ hM h
  obtain ⟨r, g, hrc, hrb, hro, hror, hrC, hrv, hcur, hpt, hsm, hg, hgc, hgp, hgs⟩ :=
    exists_fusionTurn
  obtain ⟨G, G', hG⟩ := exists_isFusionPair 3 0 (le_refl 1) (le_refl 1) (le_refl 1)
  -- the chart after some turns
  have hrow := isRowDisc_fourHoles
  have hin {C : Set ℂ} (hC : C ∈ circles 4 fourHoles) : C ⊆ holedDisc 4 fourHoles := fun z hz =>
    (circle_spec (by norm_num) (fun w hw => (hrow.mem w hw).2) hrow.pairwise hC hz).1
  have h1 (n : ℕ) : IsPieceChart X ∅ (M.points ∪ X.markedPoints) 4 fourHoles (φ ∘ r^[n]) := by
    induction n with
    | zero => exact hφ
    | succ n ih =>
      rw [Function.iterate_succ, ← Function.comp_assoc]
      exact (isPieceChart_changeModel ih hrc hrb.mapsTo hro hror
        (fun C hC => ⟨hrb.injOn.mono (hin hC), hrC C hC⟩) hrv).1
  have hV : (M.points ∪ X.markedPoints) ∩ I.boundary S ⊆ X.markedPoints := by
    rintro x ⟨hx | hx, hb⟩
    · obtain ⟨c, hc, hxc⟩ := M.points_subset hx
      exact absurd hb (disjoint_left.1 (M.disjoint_boundary c hc) hxc)
    · exact hx
  have h2 (n : ℕ) : IsParam X 3 ((φ ∘ r^[n]) ∘ G.symm) := by
    refine isParam_of_isPieceChart hS hΦ (by omega) (isPieceChart_changeModel (h1 n)
      G.symm.continuous.continuousOn (fun z hz => ?_) ⟨fun z hz => ?_, G.symm.injective.injOn,
        fun z hz => ?_⟩ (fun z _ => isOrientationPreservingAt_symm hG.orientation z)
      (fun C hC => ⟨G.symm.injective.injOn, symm_image_mem_circles hG hC⟩)
      (mapsTo_symm_vertices hG)).1 subset_union_right hV
    · rw [← apply_mem_modelDisc hG, G.apply_symm_apply]
      exact hz
    · rw [← apply_mem_modelRegion hG, G.apply_symm_apply]
      exact hz
    · exact ⟨G z, (apply_mem_modelRegion hG z).2 hz, G.symm_apply_apply z⟩
  have h3 (n : ℕ) : HasClasses X ((φ ∘ r^[n]) ∘ G.symm) M.toClass N.toClass ∨
      HasClasses X ((φ ∘ r^[n]) ∘ G.symm) N.toClass M.toClass := by
    induction n with
    | zero =>
      refine .inl ⟨fun A hA => ?_, fun B hB => ?_⟩
      · exact congrArg _ (hA.unique ((isTreeMarking_leftTree_iff hG).2 hMφ))
      · exact (toClass_eq_of_isFusionPair hG (h2 0) rfl
          ((isTreeMarking_rightTree_iff hG).2 hNφ) hB).symm
    | succ n ih =>
      have h4 := h2 (n + 1)
      rw [Function.iterate_succ, ← Function.comp_assoc] at h4 ⊢
      exact ih.symm.imp (fun h => h.turn hG (h2 n) h4 hcur hpt hsm hg hgc hgp hgs)
        fun h => h.turn hG (h2 n) h4 hcur hpt hsm hg hgc hgp hgs
  -- a lowest point on the outer circle
  have hout : sphere 0 (nodeRadius 3) ∈ modelCircles 3 := mem_modelCircles.2 (.inl rfl)
  have hO := hΦ.isBoundaryCircle (by omega) hout
  obtain ⟨k, hk⟩ : ∃ k, φ (FusionWitness.vertex k) ∈ Φ '' sphere 0 (nodeRadius 3) := by
    obtain ⟨x, hx, hxO⟩ := hO
    have hx' := hxO.superset (mem_connectedComponentIn hx)
    obtain ⟨z, ⟨K, hK, hz⟩, rfl⟩ := (h2 0).boundary_eq.subset hx
    have h5 := eq_of_isBoundaryCircle ((h2 0).isBoundaryCircle (by omega) hK) ⟨_, hx, hxO⟩
      (mem_image_of_mem _ hz) hx'
    obtain ⟨v, hv, hvK⟩ : ∃ v ∈ modelVertices 3, v ∈ K := by
      rcases hK with rfl | ⟨a, ha, rfl⟩
      · refine ⟨_, mem_insert _ _, ?_⟩
        simp [abs_of_pos (nodeRadius_pos (by omega : 1 ≤ 3))]
      · exact ⟨_, .inr ⟨a, ha, rfl⟩, by simp⟩
    obtain ⟨k, hk⟩ := FusionWitness.vertices_eq.subset (mapsTo_symm_vertices hG hv)
    exact ⟨k, h5 ▸ hk ▸ mem_image_of_mem _ hvK⟩
  obtain ⟨n, hn⟩ := exists_iterate_turn hrc hrb.injOn hror hrv hpt hsm hg.mem_left hgs k
  refine ⟨_, h2 n, eq_of_isBoundaryCircle ((h2 n).isBoundaryCircle (by omega) hout) hO
    ⟨G (FusionWitness.vertex 0), ?_, ?_⟩ hk, h3 n⟩
  · rw [← image_outer hG]
    exact mem_image_of_mem G (by simp [FusionWitness.vertex])
  · simp [hn]

end AdditionalLemmas.Lego
