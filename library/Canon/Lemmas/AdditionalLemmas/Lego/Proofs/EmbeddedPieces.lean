/-
On a closed surface of genus two, relations in embedded subsurfaces do not suffice.
-/
import Canon.Lemmas.BordismPresentation.Markings.CellWitnesses
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Completion
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Existence
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurveLabels
import Canon.Lemmas.Combinatorics.WalkHomotopy.Weight
import Canon.Lemmas.DAHA.GenusTwo.StandardCurves
import Canon.Lemmas.FurtherTheory.CutSystem.PlanarComplement
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.FurtherTheory.LocalChange.Equiv
import Canon.Lemmas.FurtherNotions.CutComplex.Capping
import Canon.Lemmas.FurtherNotions.CutComplex.TorusNeighbourhood
import Canon.Lemmas.Skein.AdjoinPeripheral

/-!
# Relations in embedded subsurfaces

The moves between the pants decompositions of a surface take place in small subsurfaces, and so do
the relations among them.  Two boundary circles of such a subsurface may lie over one curve.  On a
closed surface of genus two these subsurfaces are needed: without them no relation involves the
moves which exchange one of three curves, no two of which separate the surface.

## Main results

* `AdditionalLemmas.Lego.exists_withCurves`: such curves.
* `AdditionalLemmas.Lego.not_isSimplyConnectedWith_embedded`: relations in subsurfaces whose boundary
  circles lie over different curves do not suffice.
-/

open Set Topology Surface SimpleGraph BordismPresentation BordismPresentation.Markings
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Lego

section Seams

open Surface.GenusTwo GenusTwoDAHA GenusTwoDAHA.StandardSurface

/-- Two seams together do not separate the standard surface of genus two. -/
theorem isConnected_compl_seams (k : Fin 3) :
    IsConnected (⋃ j ∈ ({k}ᶜ : Set (Fin 3)), seam j)ᶜ := by
  let U : Set (standard 2) := {q | 0 < (q : E3) 2}
  let V : Set (standard 2) := {q | (q : E3) 2 < 0}
  have hzero : ∀ j, ∀ q ∈ seam j, (q : E3) 2 = 0 := fun j q hq => by
    fin_cases j <;> obtain ⟨z, rfl⟩ := hq <;> rfl
  have hne : (seam k).Nonempty := by fin_cases k <;> exact range_nonempty _
  have := isConnected_iff_connectedSpace.1 isConnected_setOf_prof_pos
  have hU : ConnectedSpace U := upperSheet.symm.surjective.connectedSpace upperSheet.symm.continuous
  have hV : ConnectedSpace V := lowerSheet.symm.surjective.connectedSpace lowerSheet.symm.continuous
  have heq : (⋃ j ∈ ({k}ᶜ : Set (Fin 3)), seam j)ᶜ = (U ∪ seam k) ∪ (V ∪ seam k) := by
    ext q
    simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and, mem_singleton_iff]
    constructor
    · intro hq
      rcases lt_trichotomy ((q : E3) 2) 0 with h | h | h
      · exact .inr (.inl h)
      · have h' : prof (Surface.GenusTwo.proj q) = 0 := by rw [← sq_height, h]; norm_num
        refine .inl (.inr (by_contra fun hk => ?_))
        have hq' : ∀ j, q ∉ seam j := fun j hj => hq j (fun e => hk (e ▸ hj)) hj
        simp only [prof, Surface.GenusTwo.proj, mul_eq_zero] at h'
        rcases h' with h' | h' | h'
        · exact hq' 0 ((mem_range_outerLoop_iff q).2 ⟨h, by linarith⟩)
        · exact hq' 1 ((StandardSurface.mem_range_holeLoop_iff 0 q).2
            ⟨h, by rw [holeCentre_zero]; linear_combination h'⟩)
        · exact hq' 2 ((StandardSurface.mem_range_holeLoop_iff 1 q).2
            ⟨h, by rw [holeCentre_one]; linear_combination h'⟩)
      · exact .inl (.inl h)
    · rintro ((h | h) | (h | h)) j hj hjq
      · exact (ne_of_gt h) (hzero j q hjq)
      · exact (pairwise_disjoint_seam hj).notMem_of_mem_left hjq h
      · exact (ne_of_lt h) (hzero j q hjq)
      · exact (pairwise_disjoint_seam hj).notMem_of_mem_left hjq h
  rw [heq]
  exact .union (hne.mono fun q hq => ⟨.inr hq, .inr hq⟩)
    ((isConnected_iff_connectedSpace.2 hU).subset_closure subset_union_left
      (union_subset subset_closure fun q hq => (mem_closure_sheets hq).1))
    ((isConnected_iff_connectedSpace.2 hV).subset_closure subset_union_left
      (union_subset subset_closure fun q hq => (mem_closure_sheets hq).2))

end Seams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Surface.Marking X} {U : Set S} {C : Set (Set S)}

omit [FiniteDimensional ℝ E] in
/-- If the curves other than `c` do not separate the surface, then a piece which contains `c`
contains all pairs of pants. -/
theorem region_subset_of_curve_subset (hU : M.IsAdapted U) {c : Set S} (hc : c ∈ M.curves)
    (hcU : c ⊆ U) (h : IsPreconnected (region I (M.curves \ {c}))) : region I M.curves ⊆ U := by
  obtain ⟨D, hD, hUD⟩ := hU
  obtain ⟨x, hx⟩ := curve_nonempty M hc
  have hDc : D ⊆ M.curves \ {c} := fun d hd =>
    ⟨hD hd, fun e => (mem_region.1 (subset_region hUD (hcU hx))).2 d hd (e ▸ hx)⟩
  refine (region_anti sdiff_subset).trans
    (subset_of_isPreconnected hUD h (region_anti hDc)
      ⟨x, mem_region.2 ⟨?_, fun d hd => ?_⟩, hcU hx⟩)
  · exact disjoint_left.1 (M.disjoint_boundary c hc) hx
  · exact disjoint_left.1 (M.pairwise_disjoint hc hd.1 fun e => hd.2 e.symm) hx

omit [FiniteDimensional ℝ E] in
/-- A change of such a marking outside some open set changes no curve. -/
theorem curves_eq_of_agreeOutside (h : Surface.Marking.AgreeOutside U M N)
    (hM : ∀ c ∈ M.curves, IsPreconnected (region I (M.curves \ {c})))
    (hU : ¬ region I M.curves ⊆ U) : N.curves = M.curves := by
  have hi : inner M U = ∅ := eq_empty_of_forall_notMem fun c hc =>
    hU (region_subset_of_curve_subset h.1 hc.1 hc.2 (hM c hc.1))
  have hi' : inner N U = ∅ := by
    rw [← ncard_eq_zero (finite_inner N U), ← (isPieceCount X).ncard_eq M N U h, hi, ncard_empty]
  have key : ∀ {A : Surface.Marking X}, inner A U = ∅ → {c ∈ A.curves | ¬ c ⊆ U} = A.curves :=
    fun {A} hA => sep_eq_self_iff_mem_true.2 fun c hc hcU => hA.subset ⟨hc, hcU⟩
  rw [← key hi, h.2.2.1, key hi']

/-- The classes of the markings with the given curves. -/
def withCurves (X : ESurface I S) (C : Set (Set S)) : Set (Surface.MarkingClass X) :=
  {a | ∃ M : Surface.Marking X, M.toClass = a ∧ M.curves = C}

/-- If no two of the curves separate a closed surface, then changes which leave some open set alone
keep their isotopy classes. -/
theorem toClass_mem_withCurves (hb : I.boundary S = ∅)
    (hC : ∀ c ∈ C, IsPreconnected (region I (C \ {c}))) (h : Surface.Marking.AgreeOutside U M N)
    (hU : ¬ Dense U) (hM : M.toClass ∈ withCurves X C) : N.toClass ∈ withCurves X C := by
  obtain ⟨M', hM', rfl⟩ := hM
  obtain ⟨g, hg, rfl⟩ := exists_imageMarking_eq hM'.symm
  refine ⟨imageMarking g N, toClass_imageMarking hg N,
    curves_eq_of_agreeOutside (agreeOutside_imageMarking g h) hC fun hs => hU ?_⟩
  have hd : Dense ((g : S ≃ₜ S) '' U) := fun x =>
    closure_mono hs (mem_closure_region (imageMarking g M) (by simp [hb]))
  rw [← preimage_image_eq U (g : S ≃ₜ S).injective]
  exact hd.preimage (g : S ≃ₜ S).isOpenMap

/-- Disjoint curves on a closed surface, no two of which separate it, belong to a pants
decomposition. -/
theorem exists_subset_curves {g : ℕ} (hS : IsOfType S g 0 0) (hg : 2 ≤ g) (X : ESurface I S)
    {D : Set (Set S)} (hDf : D.Finite) (hD : ∀ c ∈ D, IsSimpleClosedCurve c)
    (hDd : D.Pairwise Disjoint) (hconn : ∀ c ∈ D, ∀ d ∈ D, IsConnected (c ∪ d)ᶜ) :
    ∃ N : Surface.Marking X, D ⊆ N.curves := by
  have := X.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  have hI : I.interior S = univ := eq_univ_of_forall fun x =>
    (isPlanarAt_iff_isInteriorPoint I X.finrank_eq_two).1 (hS.isPlanarAt_of_closed x)
  obtain ⟨M, -⟩ := exists_isStandard X hS (by omega)
  let w : S ≃ₜ ↥(I.interior S) := (Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr hI.symm)
  have hw : ∀ c : Set S, w '' c = Subtype.val ⁻¹' c := fun c => by
    rw [w.image_eq_preimage_symm]
    rfl
  have hpt : ∀ c : Set S, ∃ x, c ∈ D → x ∈ c := fun c => by
    by_cases hc : c ∈ D
    · exact (hD c hc).isConnected.nonempty.imp fun x hx _ => hx
    · exact ⟨Classical.arbitrary S, fun h => (hc h).elim⟩
  choose p hp using hpt
  refine (exists_agreeOutside_carrying hS (isAdapted_interior (isConnected_interior X hS) M) hDf
    (fun c _ => hI ▸ subset_univ c) hDd (fun c hc => ?_) (fun c hc d hd hcd => ?_) p hp).imp
      fun N hN c hc => (hN.2 c hc).1
  · rw [← hw c]
    refine IsEssentialCurve.image ⟨hD c hc, ?_, not_isPeripheralLoop_of_compactSpace c⟩ w
    exact FurtherNotions.CutComplex.not_boundsDisk_of_isConnected_compl hS (ι := Unit)
      (c := fun _ => c) (fun _ => hD c hc) (fun _ x _ => hS.isPlanarAt_of_closed x)
      (by simpa [iUnion_const] using hconn c hc c hc) ()
  · rintro ⟨φ, h⟩
    have hφ : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → φ (1, t) ∈ (c ∪ d)ᶜ := fun t h0 h1 => by
      rw [← h.image_zero, ← h.image_one, ← image_union]
      rintro ⟨⟨z, s⟩, hs, e⟩
      have := h.isOpenEmbedding.injective e
      aesop
    rcases h.subset_or_disjoint (hconn c hc d hd).isPreconnected
      (disjoint_compl_left.mono_right subset_union_left)
      (disjoint_compl_left.mono_right subset_union_right) with hz | hz
    · obtain ⟨⟨z, s⟩, hs, e⟩ := hz (hφ 2 (by norm_num) (by norm_num))
      have := h.isOpenEmbedding.injective e
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl⟩ := this
      exact absurd hs.2.2 (by norm_num)
    · exact disjoint_left.1 hz (hφ (1 / 2) (by norm_num) (by norm_num))
        ⟨_, ⟨mem_univ _, by norm_num⟩, rfl⟩

open GenusTwoDAHA GenusTwoDAHA.StandardSurface in
/-- On a closed surface of genus two there are three curves which form a pants decomposition, no two
of which separate, and a pants decomposition without these curves. -/
theorem exists_withCurves (hS : IsOfType S 2 0 0) (X : ESurface I S) :
    ∃ C : Set (Set S), (∀ c ∈ C, IsPreconnected (⋃₀ (C \ {c}))ᶜ) ∧ (withCurves X C).Nonempty ∧
      (withCurves X C)ᶜ.Nonempty := by
  have := X.t2Space
  have := hS.compactSpace
  obtain ⟨e⟩ := FurtherTheory.nonempty_homeomorph_standard hS
  have hc : ∀ l, IsSimpleClosedCurve (e.symm '' standardLoops l) := fun l =>
    (isSmoothLoop_standardLoops l).isSimpleClosedCurve.image e.symm.isEmbedding
  let c : Fin 3 → Set S := fun k => e.symm '' standardLoops (.A k)
  have hd : Pairwise (Function.onFun Disjoint c) := fun i j hij =>
    (disjoint_image_iff e.symm.injective).2 (pairwise_disjoint_seam hij)
  have hthird : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
  have hconn : ∀ k, IsConnected (⋃ j ∈ ({k}ᶜ : Set (Fin 3)), c j)ᶜ := fun k => by
    have := (isConnected_compl_seams k).image e.symm e.symm.continuous.continuousOn
    rwa [image_compl_eq e.symm.bijective, image_iUnion₂] at this
  have hsep : ∀ i j, IsConnected (c i ∪ c j)ᶜ := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · have := (isConnected_compl_seam i).image e.symm e.symm.continuous.continuousOn
      rwa [union_self, ← image_compl_eq e.symm.bijective]
    · obtain ⟨k, hki, hkj⟩ := hthird i j
      convert hconn k using 2
      ext x
      have : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l ≠ k → l = i ∨ l = j := by decide
      simp only [mem_union, mem_iUnion, exists_prop, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro (h | h)
        exacts [⟨i, hki.symm, h⟩, ⟨j, hkj.symm, h⟩]
      · rintro ⟨l, hl, h⟩
        rcases this i j k l hij hki hkj hl with rfl | rfl
        exacts [.inl h, .inr h]
  have hinj : Function.Injective c := fun i j h => by_contra fun hij =>
    (hc (.A i)).isConnected.nonempty.ne_empty (disjoint_self.1 ((hd hij).mono_right h.le))
  refine ⟨range c, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    convert (hconn k).isPreconnected using 2
    ext x
    simp only [mem_sUnion, mem_sdiff, mem_range, mem_singleton_iff, mem_iUnion, exists_prop,
      mem_compl_iff]
    constructor
    · rintro ⟨_, ⟨⟨j, rfl⟩, hj⟩, h⟩
      exact ⟨j, fun e => hj (e ▸ rfl), h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨_, ⟨⟨j, rfl⟩, fun e => hj (hinj e)⟩, h⟩
  · obtain ⟨M, hM⟩ := exists_subset_curves hS le_rfl X (finite_range c)
      (by rintro _ ⟨k, rfl⟩; exact hc _)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact hd fun e => hij (e ▸ rfl))
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hsep i j)
    refine ⟨M.toClass, M, rfl, (eq_of_subset_of_ncard_le hM ?_ M.finite_curves).symm⟩
    have h3 := ncard_inner_interior hS M
    have : inner M (I.interior S) = M.curves :=
      sep_eq_self_iff_mem_true.2 fun d hd => curve_subset_interior M hd
    rw [this] at h3
    rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]
    omega
  · have hcr : ∀ i, i ≠ 0 → CrossOnce (c i) (e.symm '' standardLoops (.B 0)) := fun i hi =>
      (crossOnce_seam_oval i 0 hi).image e.symm.isOpenEmbedding
    obtain ⟨M, hM⟩ := exists_subset_curves hS le_rfl X
      (finite_singleton (e.symm '' standardLoops (.B 0))) (by rintro _ rfl; exact hc _)
      (pairwise_singleton _ _)
      (by
        rintro _ rfl _ rfl
        rw [union_self]
        exact FurtherNotions.CutComplex.isConnected_compl_of_crossOnce hS (hc (.A 1)) (hc _)
          (hcr 1 (by decide)).symm)
    refine ⟨M.toClass, fun ⟨N, hNM, hN⟩ => ?_⟩
    obtain ⟨g, hg, rfl⟩ := exists_imageMarking_eq hNM.symm
    obtain ⟨j, hj⟩ := hN.subset (mem_image_of_mem _ (hM rfl))
    obtain ⟨i, hi, hij⟩ := hthird 0 j
    have h1 := (FurtherTheory.CurveSurgery.geometricIntersection_eq_one_of_crossOnce hS (hc (.A i))
      (hc _) (hcr i hi)).1
    have h2 := geometricIntersection_le_encard_inter (.refl (c i))
      (isotopicWithCompactSupport_image_of_isotopicThrough hg (e.symm '' standardLoops (.B 0)))
    rw [← hj, (hd hij).inter_eq, encard_empty, h1] at h2
    exact absurd h2 (by norm_num)

/-- Isotopy classes of curves do not depend on the seams. -/
theorem mem_withCurves_of_curves_eq (h : N.curves = M.curves) (hM : M.toClass ∈ withCurves X C) :
    N.toClass ∈ withCurves X C := by
  obtain ⟨M', hM', rfl⟩ := hM
  obtain ⟨g, hg, rfl⟩ := exists_imageMarking_eq hM'.symm
  exact ⟨imageMarking g N, toClass_imageMarking hg N,
    congrArg (image fun c => (g : S ≃ₜ S) '' c) h⟩

open Classical in
/-- How often a step leaves the set `A` at the vertex `a`. -/
def leaves {V : Type*} (A : Set V) (a u v : V) : ℤ :=
  (if u = a ∧ v ∉ A then 1 else 0) - if v = a ∧ u ∉ A then 1 else 0

/-- A walk which stays inside a set or outside of it does not leave it. -/
theorem weight_leaves {V : Type*} {G : SimpleGraph V} {A : Set V} {a : V} (ha : a ∈ A) {u v : V}
    (p : G.Walk u v) {P : Prop} (h : ∀ x ∈ p.support, (x ∈ A ↔ P)) :
    p.weight (leaves A a) = 0 := by
  induction p with
  | nil => rfl
  | @cons u x v hux p ih =>
    have hx : u ∈ A ↔ x ∈ A := (h u (by simp)).trans (h x (by simp)).symm
    rw [Walk.weight, ih fun y hy => h y (by simp [hy]), add_zero, leaves, if_neg, if_neg, sub_zero]
    · rintro ⟨rfl, hu⟩
      exact hu (hx.2 ha)
    · rintro ⟨rfl, hu⟩
      exact hu (hx.1 ha)

open FurtherTheory in
/-- The same as `not_isSimplyConnectedWith_embedded` for pants decompositions with seams. -/
theorem not_isSimplyConnectedWith_seams (hS : IsOfType S 2 0 0) (X : ESurface I S) :
    ¬ IsSimplyConnectedWith (localChangeCells (Surface.Marking.setoid X)
      Surface.Marking.AgreeOutside {U | Surface.Marking.IsMovePiece U}
      {U | Surface.Marking.IsRelationPiece U ∧ interior (closure U) = U}) := by
  intro hG
  have hb : I.boundary S = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
      ((isPlanarAt_iff_isInteriorPoint I X.finrank_eq_two).1 (hS.isPlanarAt_of_closed x)) hx
  obtain ⟨C, hC, ⟨a, ha⟩, ⟨b, hb'⟩⟩ := exists_withCurves hS X
  have key : ∀ {M N : Surface.Marking X} {U : Set S}, Surface.Marking.AgreeOutside U M N →
      ¬ Dense U → M.toClass ∈ withCurves X C → N.toClass ∈ withCurves X C := fun h hU =>
    toClass_mem_withCurves hb (fun c hc => by simpa [region, hb] using hC c hc) h hU
  -- an edge which leaves the curves
  obtain ⟨p⟩ := hG.1.preconnected a b
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart (withCurves X C) ha hb'
  obtain ⟨U, hU, M, N, hM, hN, h⟩ : ∃ U ∈ {U | Surface.Marking.IsMovePiece U},
      ∃ M N : Surface.Marking X, M.toClass = d.fst ∧ N.toClass = d.snd ∧ M.AgreeOutside U N := by
    obtain ⟨-, ⟨U, hU, M, N, hM, hN, h⟩ | ⟨U, hU, M, N, hM, hN, h⟩⟩ := (fromRel_adj _ _ _).1 d.adj
    exacts [⟨U, hU, M, N, hM, hN, h⟩, ⟨U, hU, N, M, hN, hM, agreeOutside_symm h⟩]
  rw [← hM] at hd
  rw [← hN] at hd'
  -- the same curves with other seams
  obtain ⟨N', hc, hp, hne⟩ := exists_standardIn_ne hS h.1 (standardIn U M)
  have hcm : Compatible (outer M U) U M N' := compatible_of_eq h.1 hc hp
  set Z := splice hcm with hZ
  have hMZ : M.AgreeOutside U Z := agreeOutside_splice hcm
  have hZc : Z.curves = M.curves := (splice_curves_points hcm hc hp).1
  have hZd : Z.toClass ∈ withCurves X C := mem_withCurves_of_curves_eq hZc hd
  have hZM : Z.toClass ≠ M.toClass := (toClass_ne_of_standardIn_ne hS hMZ fun e => hne
    ((standardIn_splice hcm).symm.trans e.symm)).symm
  -- the closed walk
  have adj : ∀ {A B : Surface.Marking X}, A.toClass ≠ B.toClass → A.AgreeOutside U B →
      (localChangeGraph (Surface.Marking.setoid X) Surface.Marking.AgreeOutside
        {U | Surface.Marking.IsMovePiece U}).Adj A.toClass B.toClass := fun {A B} hAB h =>
    (fromRel_adj _ _ _).2 ⟨hAB, .inl ⟨U, hU, A, B, rfl, rfl, h⟩⟩
  have hMN := adj (ne_of_mem_of_not_mem hd hd') h
  have hNZ := adj (ne_of_mem_of_not_mem hZd hd').symm
    (agreeOutside_trans (agreeOutside_symm h) hMZ)
  have hZM' := adj hZM (agreeOutside_symm hMZ)
  have hw := (hG.2 M.toClass (.cons hMN (.cons hNZ (.cons hZM' .nil)))).weight_eq
    (w := leaves (withCurves X C) M.toClass) (fun u v => by rw [leaves, leaves]; ring)
    fun u p hp => ?_
  · have h1 : N.toClass ≠ M.toClass := fun e => hd' (e ▸ hd)
    simp [Walk.weight, leaves, hZd, hZM, h1] at hw
    exact hd' hw
  -- each cell stays inside the curves or outside of them
  have key' : ∀ {A B : Surface.Marking X} {V : Set S}, A.AgreeOutside V B → ¬ Dense V →
      (A.toClass ∈ withCurves X C ↔ B.toClass ∈ withCurves X C) := fun h hV =>
    ⟨key h hV, key (agreeOutside_symm h) hV⟩
  rcases hp with ⟨x, x₁, x₁₂, x₂, U₁, U₂, -, -, hdj, h₁, h₁', h₂, h₂', hs⟩ |
    ⟨V, ⟨hV, hVi⟩, l, hl, hs⟩
  · have hop : ∀ {A : Surface.Marking X} {V V' : Set S}, A.IsAdapted V → Disjoint V' V →
        ¬ Dense V' := fun {A V V'} hV hd h => by
      obtain ⟨D, -, hD⟩ := id hV
      exact not_disjoint_iff_nonempty_inter.2 (h.inter_open_nonempty V (isOpen_of_isAdapted hV)
        (isConnected_of_isCutComponent hD).nonempty) hd.symm
    have e := key' h₁ (hop h₂.1 hdj)
    refine weight_leaves hd p (P := x.toClass ∈ withCurves X C) ?_
    rw [hs]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    exacts [.rfl, e.symm, (e.trans (key' h₂' (hop h₁.1 hdj.symm))).symm,
      (key' h₂ (hop h₁.1 hdj.symm)).symm, .rfl]
  · have hVd : ¬ Dense V := fun hVd => by
      rw [hVd.closure_eq, interior_univ] at hVi
      rw [← hVi] at hV
      obtain ⟨k, -, hk⟩ | ⟨k, -, hk⟩ := hV <;>
        have := (eq_of_isOfType (hk.of_homeomorph (Homeomorph.Set.univ S)) hS).1 <;> omega
    refine weight_leaves hd p (P := ∃ y ∈ l, y.toClass ∈ withCurves X C) ?_
    rw [hs]
    simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun h => ⟨x, hx, h⟩, fun ⟨y, hy, h⟩ => key (hl y hy x hx) hVd h⟩

omit [FiniteDimensional ℝ E] in
open FurtherTheory in
/-- **Relations in embedded subsurfaces do not suffice.**  On a closed surface of genus two the
decompositions into pairs of pants with seam graphs, with all changes in subsurfaces of type
`(0, 3)`, `(0, 4)` and `(1, 1)` as edges, are not simply connected when the relations are only those
of subsurfaces whose boundary circles lie over different curves. -/
theorem not_isSimplyConnectedWith_embedded (hS : IsOfType S 2 0 0) (X : ESurface I S) :
    ¬ SimpleGraph.IsSimplyConnectedWith (V := MarkingClass X IsPantsTriangle)
      (localChangeCells (Marking.setoid X IsPantsTriangle) Marking.AgreeOutside
        {U | IsOfType U 0 0 3 ∨ IsOfType U 0 0 4 ∨ IsOfType U 1 0 1}
        {U | ((∃ b ≤ 5, IsOfType U 0 0 b) ∨ ∃ b ≤ 2, IsOfType U 1 0 b) ∧
          interior (closure U) = U}) := fun h => by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  let e := Marking.seamEquiv (X := X) hS (by norm_num)
  refine not_isSimplyConnectedWith_seams hS X (isSimplyConnectedWith_localChangeCells_of_equiv _
    e.symm (fun M M' => ?_) (fun U M M' => ?_) h) <;>
    obtain ⟨M, rfl⟩ := e.surjective M <;> obtain ⟨M', rfl⟩ := e.surjective M' <;>
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · exact Marking.seamEquiv_equiv_iff hS (by norm_num)
  · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_iff_left rfl

end AdditionalLemmas.Lego
