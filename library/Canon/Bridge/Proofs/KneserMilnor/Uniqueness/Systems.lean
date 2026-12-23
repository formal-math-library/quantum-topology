/-
Spheres that separate, inner pieces of equivalent decompositions, and systems seen in a manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Planar

/-!
# Spheres of systems in decompositions

* `KneserMilnor.closure_subset_of_mem_cutComponents`,
  `KneserMilnor.mem_cutComponents_of_closure_subset`: components are the open connected parts
  bounded by the spheres.
* `KneserMilnor.IsDecomposition.ne_of_sides`: an added sphere separates.
* `KneserMilnor.IsDecomposition.isTrivialPiece_of_inner`,
  `KneserMilnor.IsDecomposition.isTrivialPiece_or_of_inner`: inside a piece of a decomposition an
  equivalent one has at most one piece that is not trivial.
* `KneserMilnor.IsPlanar.image_openEmbedding`.
* `KneserMilnor.spheresOf`: the spheres of a system read in a manifold.
-/

open Set Metric Filter Function Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem isPreconnected_univ_S2 : IsPreconnected (univ : Set S2) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

section Topological

variable {X : Type*} [TopologicalSpace X] {F : Set (Set X)}

/-- An open connected part of the cut space bounded by the spheres is a component. -/
theorem mem_cutComponents_of_closure_subset {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUn : U.Nonempty) (hUF : U ⊆ cut F) (hcl : closure U ⊆ U ∪ ⋃₀ F) :
    U ∈ cutComponents F := by
  obtain ⟨x, hx⟩ := hUn
  refine ⟨x, hUF hx, subset_antisymm (hUc.subset_connectedComponentIn hx hUF) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU
    isClosed_closure.isOpen_compl (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy))
    (fun y hy => ?_) ⟨x, mem_connectedComponentIn (hUF hx), hx⟩
  by_cases hyc : y ∈ closure U
  · exact .inl ((hcl hyc).resolve_right (connectedComponentIn_subset _ _ hy :))
  · exact .inr hyc

variable [T2Space X] [LocallyConnectedSpace X]

/-- A component is bounded by the spheres. -/
theorem closure_subset_of_mem_cutComponents (hF : IsSphereFamily F) {P : Set X}
    (hP : P ∈ cutComponents F) : closure P ⊆ P ∪ ⋃₀ F := by
  intro y hy
  by_cases hyF : y ∈ ⋃₀ F
  · exact .inr hyF
  obtain ⟨z, hz, hzP⟩ := mem_closure_iff.1 hy _
    (hF.isOpen_cut.connectedComponentIn (x := y)) (mem_connectedComponentIn hyF)
  exact .inl (subset_of_mem_cutComponents hP isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) ⟨z, hz, hzP⟩ (mem_connectedComponentIn hyF))

omit [T2Space X] [LocallyConnectedSpace X] in
/-- An open embedding carries planar sets to planar sets. -/
theorem IsPlanar.image_openEmbedding {Y : Type*} [TopologicalSpace Y] {K : Set X}
    (hK : IsPlanar K) {j : X → Y} (hj : IsOpenEmbedding j) : IsPlanar (j '' K) := by
  obtain ⟨U, hU, hKU, f, hf⟩ := hK
  refine ⟨j '' U, hj.isOpenMap U hU, image_mono hKU, Function.extend j f 0,
    isOpenEmbedding_domRestrict (hj.isOpenMap U hU) ?_ ?_ fun V hVU hV => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (hj.continuousAt_iff.1 ?_).continuousWithinAt
    rw [extend_comp hj.injective]
    exact (continuousOn_iff_continuous_domRestrict.2 hf.continuous).continuousAt (hU.mem_nhds hx)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hj.injective.extend_apply, hj.injective.extend_apply] at h
    rw [injOn_iff_injective.2 hf.injective ha hb h]
  · rw [← image_preimage_eq_of_subset (hVU.trans (image_subset_range _ _)), ← image_comp,
      extend_comp hj.injective]
    exact isOpen_image_of_domRestrict hf
      (fun x hx => hj.injective.mem_set_image.1 (hVU hx)) (hV.preimage hj.continuous)

end Topological

section Decompositions

variable {M : OrientedManifold.{u} 3} [ConnectedSpace M.carrier]
  {F F' : Set (Set M.carrier)}

/-- An added sphere separates: its two sides are in different pieces. -/
theorem IsDecomposition.ne_of_sides (hF : IsDecomposition F) {c : S2 × ℝ → M.carrier}
    (hc : IsOpenEmbedding c) (hcF : range c ⊆ cut F) {u v : S2} {a b : ℝ} (ha : 0 < a)
    (hb : b < 0) :
    connectedComponentIn (cut (Insert.insert (range fun x => c (x, 0)) F)) (c (u, a)) ≠
      connectedComponentIn (cut (Insert.insert (range fun x => c (x, 0)) F)) (c (v, b)) := by
  intro heq
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  set S := range fun x => c (x, (0 : ℝ))
  set F₁ := Insert.insert S F
  have hSr : S ⊆ range c := range_subset_iff.2 fun x => mem_range_self _
  have hdisj : ∀ T ∈ F, Disjoint S T := fun T hT =>
    disjoint_left.2 fun x hxS hxT => hcF (hSr hxS) ⟨T, hT, hxT⟩
  obtain ⟨hF₁, hexc, -⟩ := hF.insert (S := S) ⟨c, hc, rfl⟩ hdisj
  have hSF : S ∉ F := fun h =>
    (IsBicollared.isConnected ⟨c, hc, rfl⟩).nonempty.ne_empty (disjoint_self.1 (hdisj S h))
  have hrc : IsPreconnected (range c) := by
    rw [← image_univ, ← univ_prod_univ]
    exact (isPreconnected_univ_S2.prod isPreconnected_univ).image c hc.continuous.continuousOn
  have hcut : cut F₁ = cut F \ S := by
    rw [cut, cut, sUnion_insert, compl_union, sdiff_eq, inter_comm]
  have hmem : ∀ (x : S2) {t : ℝ}, t ≠ 0 → c (x, t) ∈ cut F₁ := fun x t ht => by
    rw [hcut]
    exact ⟨hcF ⟨_, rfl⟩, fun ⟨y, hy⟩ => ht (congrArg Prod.snd (hc.injective hy)).symm⟩
  set K := connectedComponentIn (cut F₁) (c (u, a))
  have hKm : K ∈ cutComponents F₁ := ⟨_, hmem u ha.ne', rfl⟩
  have hK : ∀ (x : S2) {t : ℝ}, t ≠ 0 → c (x, t) ∈ K := by
    intro x t ht
    have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J → ∀ (p : S2) (r : ℝ), r ∈ J →
        c (p, r) ∈ K → t ∈ J → c (x, t) ∈ K := fun J hJ h0 p r hr hpK htJ =>
      subset_of_mem_cutComponents hKm
        ((isPreconnected_univ_S2.prod hJ).image c hc.continuous.continuousOn)
        (by rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩; exact hmem y fun h => h0 (h ▸ hs))
        ⟨_, ⟨(p, r), ⟨trivial, hr⟩, rfl⟩, hpK⟩ ⟨(x, t), ⟨trivial, htJ⟩, rfl⟩
    rcases ht.lt_or_gt with h | h
    · exact hhalf (Iio 0) isPreconnected_Iio self_notMem_Iio v b hb
        (heq.superset (mem_connectedComponentIn (hmem v hb.ne))) h
    · exact hhalf (Ioi 0) isPreconnected_Ioi self_notMem_Ioi u a ha
        (mem_connectedComponentIn (hmem u ha.ne')) h
  set W := connectedComponentIn (cut F) (c (u, a))
  have hWm : W ∈ cutComponents F := ⟨_, hcF ⟨_, rfl⟩, rfl⟩
  have hcW : range c ⊆ W := hrc.subset_connectedComponentIn ⟨_, rfl⟩ hcF
  have hsub : cut F₁ ⊆ cut F := hcut.trans_subset sdiff_subset
  have hcomp : cutComponents F₁ = Insert.insert K (cutComponents F \ {W}) := by
    ext C
    constructor
    · intro hC
      obtain ⟨hCc, hCn, hCs⟩ := cutComponents_spec hC
      rcases eq_or_ne C K with rfl | hCK
      · exact mem_insert _ _
      have hCd : ∀ x t, c (x, t) ∈ C → t = 0 := fun x t hx => by_contra fun ht =>
        hCK (pairwiseDisjoint_cutComponents.elim hC hKm
          (not_disjoint_iff.2 ⟨_, hx, hK x ht⟩))
      have hcl : closure C ⊆ C ∪ ⋃₀ F := fun y hy => by
        rcases closure_subset_of_mem_cutComponents hF₁.isSphereFamily hC hy with h | h
        · exact .inl h
        rw [sUnion_insert] at h
        refine .inr (h.resolve_left fun hyS => ?_)
        obtain ⟨_, ⟨⟨x, t⟩, rfl⟩, hxC⟩ := mem_closure_iff.1 hy _ hc.isOpen_range (hSr hyS)
        exact (hcut.subset (hCs hxC)).2 ⟨x, by rw [hCd x t hxC]⟩
      have hCF := mem_cutComponents_of_closure_subset (hF₁.isSphereFamily.isOpen_of_mem hC) hCc
        hCn (hCs.trans hsub) hcl
      refine mem_insert_of_mem _ ⟨hCF, fun h => ?_⟩
      have hx := (show C = W from h).superset (hcW ⟨(u, (0 : ℝ)), rfl⟩)
      exact (hcut.subset (hCs hx)).2 ⟨u, rfl⟩
    · rintro (rfl | ⟨hC, hCW⟩)
      · exact hKm
      obtain ⟨hCc, hCn, hCs⟩ := cutComponents_spec hC
      refine mem_cutComponents_of_closure_subset (hF.isSphereFamily.isOpen_of_mem hC) hCc hCn
        (fun y hy => hcut.superset ⟨hCs hy, fun hyS => ?_⟩)
        ((closure_subset_of_mem_cutComponents hF.isSphereFamily hC).trans
          (union_subset_union_right _ (sUnion_mono (subset_insert _ _))))
      exact hCW (pairwiseDisjoint_cutComponents.elim hC hWm
        (not_disjoint_iff.2 ⟨y, hy, hcW (hSr hyS)⟩))
  have hfin : (cutComponents F).Finite := hF.isSphereFamily.finite_cutComponents
  have hKn : K ∉ cutComponents F \ {W} := fun h => h.2 (pairwiseDisjoint_cutComponents.elim h.1 hWm
    (not_disjoint_iff.2 ⟨_, hK u ha.ne', hcW ⟨_, rfl⟩⟩))
  simp only [excess] at hexc
  rw [hcomp, ncard_insert_of_notMem hKn hfin.sdiff, ncard_sdiff_singleton_add_one hWm hfin,
    ncard_insert_of_notMem hSF hF.isSphereFamily.finite] at hexc
  push_cast at hexc
  omega

omit [ConnectedSpace M.carrier] in
/-- A piece capped by a three-sphere is trivial. -/
theorem CapsTo.isTrivialPiece {A : Set M.carrier} {Y : OrientedManifold.{u} 3} (h : CapsTo A Y)
    (hY : Nonempty (Y.carrier ≃ₜ S3)) : IsTrivialPiece A := by
  obtain ⟨-, e, he, -⟩ := h
  obtain ⟨φ⟩ := hY
  refine ⟨φ ∘ e, φ.isOpenEmbedding.comp he.1, ?_⟩
  rw [image_comp, ← φ.image_compl]
  exact he.2.image φ

/-- Inside a piece capped by `Y` an equivalent decomposition has no piece capped by another
manifold, and at most one by `Y`. -/
private theorem ncard_inner_le (hF : IsDecomposition F) (hF' : IsDecomposition F')
    (heq : IsEquivalent F F') {W : Set M.carrier}
    (hrest : cutComponents F \ {W} ⊆ cutComponents F') {Y : OrientedManifold.{u} 3}
    (hY : ¬ Nonempty (Y.carrier ≃ₜ S3)) {T : Set (Set M.carrier)}
    (hT : T ⊆ cutComponents F') (hTY : ∀ A ∈ T, CapsTo A Y)
    (hTW : ∀ A ∈ T, A ∉ cutComponents F \ {W}) :
    T.ncard ≤ 1 ∧ (T.Nonempty → CapsTo W Y) := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have hfin : (cutComponents F).Finite := hF.isSphereFamily.finite_cutComponents
  have hfin' : (cutComponents F').Finite := hF'.isSphereFamily.finite_cutComponents
  set Rs := {C ∈ cutComponents F \ {W} | CapsTo C Y}
  have hRs : Rs.Finite := hfin.subset fun C hC => hC.1.1
  have hTfin : T.Finite := hfin'.subset hT
  have h1 : T.ncard + Rs.ncard ≤ capCount F' Y := by
    rw [← ncard_union_eq (disjoint_left.2 fun A hA hA' => hTW A hA hA'.1) hTfin hRs, capCount]
    refine ncard_le_ncard ?_ (hfin'.subset fun C hC => hC.1)
    rintro C (hC | hC)
    exacts [⟨hT hC, hTY C hC⟩, ⟨hrest hC.1, hC.2⟩]
  have h2 : capCount F Y ≤ Rs.ncard + 1 :=
    (ncard_le_ncard (fun C hC => (eq_or_ne C W).imp_right fun h => (⟨⟨hC.1, h⟩, hC.2⟩ : C ∈ Rs))
      (hRs.insert W)).trans (ncard_insert_le W Rs)
  rw [← heq.2 Y hY] at h1
  refine ⟨by omega, fun hTn => by_contra fun hWY => ?_⟩
  have h3 : capCount F Y ≤ Rs.ncard := ncard_le_ncard
    (fun C hC => (⟨⟨hC.1, fun h => hWY ((show C = W from h) ▸ hC.2)⟩, hC.2⟩ : C ∈ Rs)) hRs
  have := (ncard_pos hTfin).2 hTn
  omega

/-- Inside a trivial piece an equivalent decomposition has trivial pieces only. -/
theorem IsDecomposition.isTrivialPiece_of_inner (hF : IsDecomposition F) (hF' : IsDecomposition F')
    (heq : IsEquivalent F F') {W : Set M.carrier}
    (hrest : cutComponents F \ {W} ⊆ cutComponents F') (hWt : IsTrivialPiece W) {A : Set M.carrier}
    (hA : A ∈ cutComponents F') (hAW : A ∉ cutComponents F \ {W}) : IsTrivialPiece A := by
  by_contra hAt
  obtain ⟨Y, hAY, -⟩ := (hF'.isGoodPiece A hA).resolve_left hAt
  by_cases hY : Nonempty (Y.carrier ≃ₜ S3)
  · exact hAt (hAY.isTrivialPiece hY)
  · exact hY (((ncard_inner_le hF hF' heq hrest hY (T := {A}) (by simpa using hA)
      (by simpa using hAY) (by simpa using hAW)).2 (singleton_nonempty A))
        |>.nonempty_homeomorph_of_trivial hWt)

/-- Inside a piece an equivalent decomposition has at most one piece that is not trivial. -/
theorem IsDecomposition.isTrivialPiece_or_of_inner (hF : IsDecomposition F)
    (hF' : IsDecomposition F') (heq : IsEquivalent F F') {W : Set M.carrier}
    (hW : W ∈ cutComponents F) (hrest : cutComponents F \ {W} ⊆ cutComponents F')
    {A B : Set M.carrier} (hA : A ∈ cutComponents F') (hB : B ∈ cutComponents F') (hAB : A ≠ B)
    (hAW : A ∉ cutComponents F \ {W}) (hBW : B ∉ cutComponents F \ {W}) :
    IsTrivialPiece A ∨ IsTrivialPiece B := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  by_contra! h
  obtain ⟨Y, hAY, -⟩ := (hF'.isGoodPiece A hA).resolve_left h.1
  obtain ⟨Y', hBY, -⟩ := (hF'.isGoodPiece B hB).resolve_left h.2
  have hY : ¬ Nonempty (Y.carrier ≃ₜ S3) := fun hh => h.1 (hAY.isTrivialPiece hh)
  have hY' : ¬ Nonempty (Y'.carrier ≃ₜ S3) := fun hh => h.2 (hBY.isTrivialPiece hh)
  have hWY := (ncard_inner_le hF hF' heq hrest hY (T := {A}) (by simpa using hA)
      (by simpa using hAY) (by simpa using hAW)).2 (singleton_nonempty A)
  have hWY' := (ncard_inner_le hF hF' heq hrest hY' (T := {B}) (by simpa using hB)
      (by simpa using hBY) (by simpa using hBW)).2 (singleton_nonempty B)
  obtain ⟨hWc, hWn, -⟩ := cutComponents_spec hW
  have hBY' : CapsTo B Y :=
    hBY.of_homeomorphic (hWY'.unique (hF.isSphereFamily.isOpen_of_mem hW) hWc hWn hWY)
  have h2 := (ncard_inner_le hF hF' heq hrest hY (T := {A, B})
    (insert_subset hA (by simpa using hB)) (by rintro C (rfl | rfl) <;> assumption)
    (by rintro C (rfl | rfl) <;> assumption)).1
  rw [ncard_pair hAB] at h2
  omega

end Decompositions

section Spheres

variable {N : Type*} [TopologicalSpace N] {X : Type*} [TopologicalSpace X]

/-- The spheres of a system read in a space around it. -/
def spheresOf (ι : N → X) (h : N → ℝ) : Set (Set X) :=
  {S | ∃ x, h x = 0 ∧ ι '' connectedComponentIn {y | h y = 0} x = S}

variable {ι : N → X} {h : N → ℝ}

omit [TopologicalSpace X] in
/-- The system of the other side has the same spheres. -/
theorem spheresOf_neg : spheresOf ι (fun x => -h x) = spheresOf ι h := by
  simp [spheresOf]

omit [TopologicalSpace X] in
/-- The spheres fill the zeros. -/
theorem sUnion_spheresOf : ⋃₀ spheresOf ι h = ι '' {x | h x = 0} := by
  refine subset_antisymm (sUnion_subset ?_) ?_
  · rintro _ ⟨x, -, rfl⟩
    exact image_mono (connectedComponentIn_subset _ _)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mem_image_of_mem ι (mem_connectedComponentIn hx)⟩

variable [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- The spheres of a system form a family. -/
theorem IsSphereSystem.isSphereFamily (hh : IsSphereSystem h) (hι : IsOpenEmbedding ι) :
    IsSphereFamily (spheresOf ι h) := by
  refine ⟨(hh.finite_spheres.image (ι '' ·)).subset ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    refine (disjoint_image_iff hι.injective).2 (disjoint_left.2 fun z hzx hzy => hne ?_)
    rw [connectedComponentIn_eq hzx, connectedComponentIn_eq hzy]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hmid, -⟩ := hh.exists_collar_univ hx
    exact ⟨ι ∘ c, hι.comp hc, by rw [← hmid, ← range_comp]; rfl⟩

omit [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] in
/-- The function has one sign on a connected set of the space off its zeros, where that set meets
the image of its domain in a connected set. -/
theorem pos_of_isPreconnected_preimage (hι : IsEmbedding ι) (hh : Continuous h) {Z : Set X}
    (hZ : IsPreconnected (Z ∩ range ι)) (h0 : ∀ z, ι z ∈ Z → h z ≠ 0) {a b : N} (ha : ι a ∈ Z)
    (hb : ι b ∈ Z) (hpos : 0 < h a) : 0 < h b := by
  have hc : IsPreconnected (ι ⁻¹' Z) := by
    rw [← hι.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
    exact hZ
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := hc.intermediate_value hb ha hh.continuousOn
    ⟨le_of_not_gt hle, hpos.le⟩
  exact h0 y hy hy0

end Spheres

end KneserMilnor
