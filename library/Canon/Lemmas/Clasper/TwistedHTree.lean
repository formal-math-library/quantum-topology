/-
The H-tree with twisted leaves, and surgery along it in the 3-sphere.
-/
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.SphereCocycle
import Canon.Lemmas.Clasper.TenCoreCocycle
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# The H-tree with twisted leaves

Composing the charts of the four leaves of the H-tree with the twist `Clasper.leafTwist` gives a
tree clasper with two nodes whose leaves are unlinked unknots with framing of absolute value `1`.
The twist fixes the cores, so its ten cores are those of the H-tree, and the cocycle
`Clasper.exists_isCocycleOn_tenCores` is trivial on its ten parallels.  So surgery along it in the
3-sphere gives a manifold which is not simply connected.

## Main definitions and results

* `Clasper.twistedHTree`, `Clasper.twistedHTube`: the clasper in the model space and its ten solid
  tori.
* `Clasper.isConnected_twistedHTree_carrier`, `Clasper.isSurgeryTube_twistedHTree`.
* `Clasper.abs_twistedHChart_le`: it lies in a bounded region.
* `Clasper.exists_isSurgeryResult_sphereHTree`: surgery along it in the sphere gives a closed
  oriented manifold which is not simply connected.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper

/-- The star charts of the H-tree with twisted leaves: those of the H-tree, composed with the
twist on each leaf. -/
def twistedHChart (c : Fin 4 ⊕ Fin 0 ⊕ Fin 2) : ℝ × ℂ → ℝ × ℂ :=
  hexChart (hDir c) (hRe c) (hIm c) ∘ leafAdjust leafTwist c

/-- The charts of the H-tree with twisted leaves form an atlas. -/
theorem isAtlas_twistedHChart :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))
      (fun l : Fin 4 => hexChart (hDir (Sum.inl l)) (hRe (Sum.inl l)) (hIm (Sum.inl l)) ''
        (leafTwist '' stdAnnulus))
      hTree.diskLeaf hTree.node hTree.edge hEnds (fun _ => false) twistedHChart :=
  (isAtlas_hexLattice ∅ hEnds hDir hRe hIm isHexLayout_hTree (fun _ _ _ => id) (fun _ _ _ => id)
      fun d => d.elim0).precomp_leaves
    (fun _ hp => (leafTwist_mem hp).1) contMDiffOn_leafTwist injOn_leafTwist
    (fun _ hp => preservesAt_leafTwist hp) fun _ hp => leafTwist_of_mem_stdStrip hp

/-- The H-tree with twisted leaves: two nodes joined by an edge, and at each two leaves which are
unknots with a framing of absolute value `1`, in the model space. -/
def twistedHTree : GraphClasper
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
    (∅ : Set (ℝ × ℂ)) where
  numLeaves := 4
  numDiskLeaves := 0
  numNodes := 2
  numEdges := 5
  leaf := fun l => hexChart (hDir (Sum.inl l)) (hRe (Sum.inl l)) (hIm (Sum.inl l)) ''
    (leafTwist '' stdAnnulus)
  diskLeaf := hTree.diskLeaf
  node := hTree.node
  edge := hTree.edge
  exists_atlas' := ⟨hEnds, fun _ => false, twistedHChart, isAtlas_twistedHChart⟩

/-- The ten solid tori of the H-tree with twisted leaves. -/
def twistedHTube (y : Fin 5 × Bool) : ℝ × ℂ → ℝ × ℂ :=
  placeTube twistedHChart discCompress (hEnds.symm y)

/-- The surface of the H-tree with twisted leaves is connected. -/
theorem isConnected_twistedHTree_carrier : IsConnected twistedHTree.carrier := by
  refine ⟨⟨hexChart (hDir (Sum.inr (Sum.inr 0))) (hRe (Sum.inr (Sum.inr 0)))
    (hIm (Sum.inr (Sum.inr 0))) (slotRot 0 (0, 2)),
    Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), _, (slotRot_two_mem_stdAnnulus 0).1, rfl⟩))⟩,
    isAtlas_twistedHChart.isPreconnected_carrier (Sum.inr (Sum.inr (0 : Fin 2))) ?_⟩
  have h01 : IsJoined hEnds (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) := by decide
  have h0 : ∀ c, IsJoined hEnds (Sum.inr (Sum.inr 0)) c ∨
      IsJoined hEnds (Sum.inr (Sum.inr 1)) c := by
    decide
  intro c
  rcases h0 c with hc | hc
  · exact Relation.ReflTransGen.single hc
  · exact (Relation.ReflTransGen.single h01).tail hc

/-- The solid tori are a system of solid tori around the framed link of the clasper. -/
theorem isSurgeryTube_twistedHTree :
    twistedHTree.IsSurgeryTube (⋃ c, twistedHChart c '' chartDomain c) twistedHTube :=
  ⟨hEnds, fun _ => false, twistedHChart, isAtlas_twistedHChart, rfl, fun x t w hw =>
    (congrArg (fun z => placeTube twistedHChart discCompress z (t, w))
      (hEnds.symm_apply_apply x)).trans
        (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)⟩

/-- The chart of a node: the node `0` at the origin and the node `1` its image under the half
turn of the band. -/
theorem twistedHChart_node (p : ℝ × ℂ) :
    twistedHChart (Sum.inr (Sum.inr 0)) p = p ∧
      twistedHChart (Sum.inr (Sum.inr 1)) p = stdFlip false p := by
  constructor
  · show hexChart 0 0 0 p = p
    rw [hexChart_zero]
    rfl
  · show hexChart 3 2 0 p = stdFlip false p
    rw [hexChart_eq_stdFlip_hexChart (k := 0) (m := 0) (n := 0) (by decide) (by decide)
      (by decide), hexChart_zero]
    rfl

/-- The chart of a leaf: the leaves `0`, `1` at the slots `1`, `2` of the node `0` and the leaves
`2`, `3` their images under the half turn of the band. -/
theorem twistedHChart_leaf (p : ℝ × ℂ) :
    twistedHChart (Sum.inl 0) p = slotRot 1 (stdFlip false (leafTwist p)) ∧
      twistedHChart (Sum.inl 1) p = slotRot 2 (stdFlip false (leafTwist p)) ∧
      twistedHChart (Sum.inl 2) p = stdFlip false (slotRot 1 (stdFlip false (leafTwist p))) ∧
      twistedHChart (Sum.inl 3) p = stdFlip false (slotRot 2 (stdFlip false (leafTwist p))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show hexChart 5 (-1) 1 (leafTwist p) = _
    rw [hexChart_eq_slotRot_stdFlip 1 (by decide) (by decide) (by decide)]
  · show hexChart 7 (-1) (-1) (leafTwist p) = _
    rw [hexChart_eq_slotRot_stdFlip 2 (by decide) (by decide) (by decide)]
  · show hexChart 8 3 (-1) (leafTwist p) = _
    rw [hexChart_eq_stdFlip_hexChart (k := 5) (m := -1) (n := 1) (by decide) (by decide)
      (by decide), hexChart_eq_slotRot_stdFlip 1 (by decide) (by decide) (by decide)]
  · show hexChart 10 3 1 (leafTwist p) = _
    rw [hexChart_eq_stdFlip_hexChart (k := 7) (m := -1) (n := -1) (by decide) (by decide)
      (by decide), hexChart_eq_slotRot_stdFlip 2 (by decide) (by decide) (by decide)]

/-- The chart of the constituent at a place, on the points given in the coordinates of its
slot. -/
theorem twistedHChart_place (v : Fin 4 ⊕ Fin 0 ⊕ Fin 2 × Fin 3) (p : ℝ × ℂ) :
    twistedHChart (endConstituent v) (slotRot (endSlot v) p) =
      Sum.elim ![slotRot 1 (stdFlip false (leafTwist p)), slotRot 2 (stdFlip false (leafTwist p)),
          stdFlip false (slotRot 1 (stdFlip false (leafTwist p))),
          stdFlip false (slotRot 2 (stdFlip false (leafTwist p)))]
        (Sum.elim (fun _ => p)
          fun x => if x.1 = 0 then slotRot x.2 p else stdFlip false (slotRot x.2 p)) v := by
  rcases v with l | d | ⟨i, k⟩
  · show twistedHChart (Sum.inl l) (slotRot 0 p) = _
    rw [slotRot_zero]
    obtain ⟨h0, h1, h2, h3⟩ := twistedHChart_leaf p
    fin_cases l
    exacts [h0, h1, h2, h3]
  · exact d.elim0
  · show twistedHChart (Sum.inr (Sum.inr i)) (slotRot k p) = _
    fin_cases i
    exacts [(twistedHChart_node _).1, (twistedHChart_node _).2]

/-- The charts of the clasper stay in a bounded region of the model space. -/
theorem abs_twistedHChart_le (c : Fin 4 ⊕ Fin 0 ⊕ Fin 2) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    |(twistedHChart c p).1| ≤ 1 ∧ ‖(twistedHChart c p).2‖ ≤ 20 := by
  have hdisk : ∀ q ∈ diskLeafDomain, |q.1| ≤ 1 ∧ ‖q.2‖ ≤ 7 := by
    rintro q (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1.le, by linarith⟩
    · refine ⟨h1.le, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
      rw [abs_of_pos h2]
      linarith
  have hflip : ∀ {q : ℝ × ℂ} {r : ℝ}, |q.1| ≤ 1 ∧ ‖q.2‖ ≤ r →
      |(stdFlip false q).1| ≤ 1 ∧ ‖(stdFlip false q).2‖ ≤ 26 / 5 + r := by
    rintro q r ⟨h1, h2⟩
    rw [stdFlip_false]
    refine ⟨h1, (norm_sub_le _ _).trans (add_le_add ?_ h2)⟩
    norm_num
  have hrot : ∀ {q : ℝ × ℂ} {r : ℝ} (k : Fin 3), |q.1| ≤ 1 ∧ ‖q.2‖ ≤ r →
      |(slotRot k q).1| ≤ 1 ∧ ‖(slotRot k q).2‖ ≤ r := by
    rintro q r k ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show ‖slotDir k * q.2‖ ≤ r
    rwa [norm_mul, norm_slotDir, one_mul]
  have hle : ∀ {q : ℝ × ℂ} {r : ℝ}, r ≤ 20 → |q.1| ≤ 1 ∧ ‖q.2‖ ≤ r → |q.1| ≤ 1 ∧ ‖q.2‖ ≤ 20 :=
    fun hr h => ⟨h.1, h.2.trans hr⟩
  rcases c with l | d | v
  · have hq := hdisk _ (leafTwist_mem (show p ∈ leafDomain from hp)).1.1
    obtain ⟨h0, h1, h2, h3⟩ := twistedHChart_leaf p
    rcases (show ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by decide) l with
      rfl | rfl | rfl | rfl
    · rw [h0]
      exact hle (by norm_num) (hrot 1 (hflip hq))
    · rw [h1]
      exact hle (by norm_num) (hrot 2 (hflip hq))
    · rw [h2]
      exact hle (by norm_num) (hflip (hrot 1 (hflip hq)))
    · rw [h3]
      exact hle (by norm_num) (hflip (hrot 2 (hflip hq)))
  · exact d.elim0
  · have hq : |p.1| ≤ 1 ∧ ‖p.2‖ ≤ 7 := by
      rcases (show p ∈ nodeDomain from hp) with ⟨h1, h2⟩ | h
      · exact ⟨h1.le, by linarith⟩
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
        exact hrot k (hdisk q (Or.inr hq))
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) v with rfl | rfl
    · rw [(twistedHChart_node p).1]
      exact hle (by norm_num) hq
    · rw [(twistedHChart_node p).2]
      exact hle (by norm_num) (hflip hq)

/-- A point is off the ten cores if and only if it is in `Clasper.tenCoreComplement`. -/
theorem mem_tenCoreComplement_iff (p : ℝ × ℂ) :
    p ∈ tenCoreComplement ↔ ∀ (v : Fin 4 ⊕ Fin 0 ⊕ Fin 2 × Fin 3) (t : ℝ),
      twistedHChart (endConstituent v) (slotRot (endSlot v) (stdTube (t, 0))) ≠ p := by
  constructor
  · rintro ⟨h1, h2⟩ v t hv
    rw [twistedHChart_place] at hv
    rcases v with l | d | ⟨i, k⟩
    · simp only [Sum.elim_inl, leafTwist_stdTube_zero] at hv
      fin_cases l
      · exact h1 (1, true) ((wallLevel_true_eq_zero_iff _ _).2 ⟨t, hv⟩)
      · exact h1 (2, true) ((wallLevel_true_eq_zero_iff _ _).2 ⟨t, hv⟩)
      · exact h2 (1, true) ((wallLevel_true_eq_zero_iff _ _).2
          ⟨t, by rw [← hv]; simp [stdFlip_stdFlip]⟩)
      · exact h2 (2, true) ((wallLevel_true_eq_zero_iff _ _).2
          ⟨t, by rw [← hv]; simp [stdFlip_stdFlip]⟩)
    · exact d.elim0
    · fin_cases i
      · exact h1 (k, false) ((wallLevel_false_eq_zero_iff _ _).2 ⟨t, by simpa using hv⟩)
      · exact h2 (k, false) ((wallLevel_false_eq_zero_iff _ _).2
          ⟨t, by rw [← hv]; simp [stdFlip_stdFlip]⟩)
  · intro h
    refine ⟨?_, ?_⟩ <;> rintro ⟨k, b⟩ hx <;> cases b
    · obtain ⟨t, ht⟩ := (wallLevel_false_eq_zero_iff _ _).1 hx
      exact h (Sum.inr (Sum.inr (0, k))) t (by rw [twistedHChart_place]; simpa using ht)
    · obtain ⟨t, ht⟩ := (wallLevel_true_eq_zero_iff _ _).1 hx
      fin_cases k
      · exact h (Sum.inr (Sum.inr (1, 0))) t
          (by rw [twistedHChart_place]; simpa [slotRot_zero] using ht)
      · exact h (Sum.inl 0) t
          (by rw [twistedHChart_place]; simpa [leafTwist_stdTube_zero] using ht)
      · exact h (Sum.inl 1) t
          (by rw [twistedHChart_place]; simpa [leafTwist_stdTube_zero] using ht)
    · obtain ⟨t, ht⟩ := (wallLevel_false_eq_zero_iff _ _).1 hx
      refine h (Sum.inr (Sum.inr (1, k))) t ?_
      rw [twistedHChart_place]
      simp [ht, stdFlip_stdFlip]
    · obtain ⟨t, ht⟩ := (wallLevel_true_eq_zero_iff _ _).1 hx
      have hp : p = stdFlip false (slotRot k (stdFlip false (stdTube (t, 0)))) := by
        rw [ht, stdFlip_stdFlip]
      fin_cases k
      · exact h (Sum.inr (Sum.inr (0, 0))) t
          (by rw [twistedHChart_place, hp]; simp [slotRot_zero, stdFlip_stdFlip])
      · exact h (Sum.inl 2) t
          (by rw [twistedHChart_place, hp]; simp [leafTwist_stdTube_zero])
      · exact h (Sum.inl 3) t
          (by rw [twistedHChart_place, hp]; simp [leafTwist_stdTube_zero])

/-- The H-tree with twisted leaves in the 3-sphere. -/
def sphereHTree : GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  twistedHTree.map (Manifold.sphereOrientation 3) ∅ modelToSphere
    contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)

/-- The surface of the H-tree with twisted leaves in the sphere is connected. -/
theorem isConnected_sphereHTree_carrier : IsConnected sphereHTree.carrier := by
  rw [sphereHTree, GraphClasper.carrier_map]
  exact isConnected_twistedHTree_carrier.image _
    contMDiff_modelToSphere.continuous.continuousOn

/-- The H-tree with twisted leaves has no basic component. -/
theorem isAllowable_sphereHTree : sphereHTree.IsAllowable :=
  (GraphClasper.isAllowable_iff_of_isConnected isConnected_sphereHTree_carrier).2
    ⟨rfl, Nat.zero_lt_two⟩

/-- **Surgery on the H-tree with twisted leaves in the sphere**: a closed oriented surgery result,
obtained along the tube of its ten solid tori, which is not simply connected. -/
theorem exists_isSurgeryResult_sphereHTree :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (c : ℕ) (e : Fin c ≃ Fin 5 × Bool)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c) (T : Knot.Tube L),
      (∀ j, (T j : ℝ × ℂ → _) = modelToSphere ∘ twistedHTube (e j)) ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
        N.orientation ∧
      sphereHTree.IsSurgeryResult N.orientation ∧ ¬ SimplyConnectedSpace N.carrier := by
  have hA : IsAtlas (Manifold.sphereOrientation 3)
      (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      sphereHTree.leaf sphereHTree.diskLeaf sphereHTree.node sphereHTree.edge hEnds
      (fun _ => false) (fun c => modelToSphere ∘ twistedHChart c) :=
    isAtlas_twistedHChart.map contMDiff_modelToSphere injective_modelToSphere
      preserves_modelToSphere
      (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)
  obtain ⟨c, e, L, T, hT, hTo⟩ := hA.exists_tube isDiscCompression_discCompress
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ({ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
       orientation := Manifold.sphereOrientation 3 } : BordismB.ClosedOrientedManifold 3) T hTo
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  refine ⟨N, c, e, L, T, fun j => hT j, hN, ⟨⋃ a, (modelToSphere ∘ twistedHChart a) ''
    chartDomain a, fun y => placeTube (fun a => modelToSphere ∘ twistedHChart a) discCompress
      (hEnds.symm y), ⟨hEnds, fun _ => false, _, hA, rfl, fun x t w hw => ?_⟩,
    c, e, L, T, hT, hN⟩, ?_⟩
  · exact (congrArg (fun z => placeTube (fun a => modelToSphere ∘ twistedHChart a) discCompress z
      (t, w)) (hEnds.symm_apply_apply x)).trans
        (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)
  obtain ⟨Φ, hΦ, hn, hn', hl, hl', m, hm, hm01, hmE, hval⟩ := exists_isCocycleOn_tenCores
  refine not_simplyConnectedSpace_of_isCocycleOn
    (fun j p => twistedHChart (endConstituent (hEnds.symm (e j)))
      (slotRot (endSlot (hEnds.symm (e j))) p))
    (fun j t w hw => ?_) (fun p => ?_) hΦ (fun j hj => ?_) hm hm01 hmE hval hN
  · rw [hT j]
    exact placeTube_of_norm_le_one _ isDiscCompression_discCompress _ t hw
  · rw [mem_tenCoreComplement_iff]
    exact ⟨fun h j t => h (hEnds.symm (e j)) t, fun h v t => by
      have h' := h (e.symm (hEnds v)) t
      have e1 : hEnds.symm (e (e.symm (hEnds v))) = v :=
        (congrArg hEnds.symm (e.apply_symm_apply _)).trans (hEnds.symm_apply_apply v)
      exact fun hp => h' ((congrArg (fun z => twistedHChart (endConstituent z)
        (slotRot (endSlot z) (stdTube (t, 0)))) e1).trans hp)⟩
  · simp only [twistedHChart_place] at hj ⊢
    generalize hEnds.symm (e j) = v at hj ⊢
    rcases v with l | d | ⟨i, k⟩
    · fin_cases l
      exacts [hl 1 (by decide) hj, hl 2 (by decide) hj, hl' 1 (by decide) hj,
        hl' 2 (by decide) hj]
    · exact d.elim0
    · fin_cases i
      exacts [hn k hj, hn' k hj]

end Clasper
