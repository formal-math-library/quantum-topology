/-
Spanning a bundle component through its squares from its blocks.
-/
import Canon.Bridge.Proofs.Manifold3.FibredPieceInjective
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.Squares
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Characteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Transport
import Canon.Lemmas.Manifold3.AnnulusBoundaryIncompressible
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.SkeinStructure.Guts.Arcs.BlocksEuler
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Marked
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Prism
import Canon.Lemmas.Topology.DiscCone

/-!
# Bundle components from their blocks

A component of a fibred submanifold given as blocks glued along rectangles, the squares among
them, is spanned through the squares by `-χ` discs.  A component whose blocks have no marked point
has no square, does not reach the parabolic part and so has `χ ≥ 0`: it is a solid torus, as a
single block would be a ball round an essential annulus.  When the component is the whole
manifold, it is spanned by `1 - χ` squares alone.

## Main results

* `SkeinStructure.Guts.exists_spans_of_blocks`
* `SkeinStructure.Guts.exists_spans_univ_of_blocks`
-/

open Set Topology Metric Manifold3 AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A loop of a `π₁`-injective part that contracts in the space contracts in the part. -/
theorem exists_homotopic_const_of_isPi1Injective {X : Type*} [TopologicalSpace X] {W : Set X}
    (hW : IsPi1Injective W) (γ : C(Circle, ↥W))
    (h : ∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
      (ContinuousMap.const Circle x)) :
    ∃ w, γ.Homotopic (ContinuousMap.const Circle w) := by
  obtain ⟨d, hd⟩ := Circle.exists_extension_closedBall_of_nullhomotopic h
  obtain ⟨g, hg, hgW, hgd⟩ := hW.exists_extension d d.continuous fun z hz => by
    obtain ⟨u, rfl⟩ : ∃ u : Circle, Circle.toClosedBall u = z :=
      ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext rfl⟩
    rw [hd]
    exact (γ u).2
  exact ContinuousMap.nullhomotopic_of_extends_closedBall γ
    ⟨fun z => ⟨g z, hgW (mem_range_self z)⟩, hg.subtype_mk _⟩ fun u => Subtype.ext (by
      show g _ = _
      rw [hgd _ (Circle.norm_coe u)]
      exact hd u)

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X}

/-- Each block has a rim point off the inside of the arcs. -/
theorem freeRim_nonempty {b k : ℕ} (B : Blocks P W b k) (r : Fin b) :
    (B.freeRim r).Nonempty := by
  by_cases h : ∃ j, B.owner j = r
  · obtain ⟨j, rfl⟩ := h
    exact ⟨B.arc j 0, B.norm_arc j 0, fun i hi t ht =>
      Or.inl (B.arc_eq_arc hi ht).2⟩
  · exact ⟨anglePoint 0, norm_anglePoint 0, fun j hj => absurd ⟨j, hj⟩ h⟩

/-- Blocks that fill the space have a marked point. -/
theorem exists_marked_of_eq_univ {b k : ℕ} (B : Blocks P W b k) (r : Fin b) (hW : W = univ) :
    ∃ r, (B.marked r).Nonempty := by
  by_contra hno
  obtain ⟨z, hz, harc⟩ := B.freeRim_nonempty r
  refine B.notMem_interior r z hz harc (fun h => hno ⟨r, z, h⟩) 0 ?_
  simp [hW]

/-- Without marked points blocks merge to a single one. -/
theorem exists_single [T2Space X] (hW : IsPreconnected W) :
    ∀ {b k : ℕ}, Blocks P W (b + 1) k →
      ∃ k', ∃ _ : Blocks P W 1 k', (k' : ℤ) - 1 = k - (b + 1 : ℕ) := by
  intro b
  induction b with
  | zero => exact fun {k} B => ⟨k, B, by simp⟩
  | succ b ih =>
    intro k B
    obtain ⟨e, hne⟩ : ∃ e, B.owner (e, false) ≠ B.owner (e, true) := by
      by_contra! hself
      obtain ⟨i, hi, -⟩ := B.exists_keep_owner hW (keep := ∅) (fun i _ => hself i)
        (show (1 : Fin (b + 2)) ≠ 0 by simp)
      simp at hi
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => (h ▸ e).elim0
    obtain ⟨C, -, -, -⟩ := B.exists_merge e hne
    obtain ⟨k', B', h⟩ := ih C
    exact ⟨k', B', by omega⟩

end Blocks

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C : Set X}

omit [T2Space X] in
/-- A point of a component of a set that is interior to the set is interior to the component. -/
theorem mem_interior_connectedComponentIn [LocallyConnectedSpace X] {C : Set X} {x y : X}
    (hy : y ∈ connectedComponentIn C x) (hyC : y ∈ interior C) :
    y ∈ interior (connectedComponentIn C x) := by
  refine interior_maximal ?_ isOpen_interior.connectedComponentIn (mem_connectedComponentIn hyC)
  rw [connectedComponentIn_eq hy]
  exact connectedComponentIn_mono y interior_subset

omit [T2Space X] in
/-- A point of a component of a fibred submanifold in the parabolic part is interior to it. -/
theorem mem_interior_component_of_mem_parabolic (hX : IsPared P)
    (hC : IsFibredSubmanifold P C) {x y : X} (hy : y ∈ connectedComponentIn C x)
    (hyp : y ∈ parabolic P) : y ∈ interior (connectedComponentIn C x) := by
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  have hyC : y ∈ interior C := by
    by_contra h
    obtain ⟨hcl, -, -, 𝒜, h𝒜, -, hfr⟩ := hC
    obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1
      (hfr.subset (hcl.frontier_eq.symm.subset ⟨connectedComponentIn_subset _ _ hy, h⟩))
    obtain ⟨c, hc, hr, hends, -, -⟩ := h𝒜 A hA
    obtain ⟨⟨z, u⟩, rfl⟩ := hr.symm.subset hyA
    have hb : c ((z, u), 0) ∈ TopManifold.boundary 3 X :=
      closure_minimal sdiff_subset
        (TopManifold.isClosed_boundary_of_forall_exists_chart fun v =>
          hX.isManifold.exists_halfSpace_chart v) hyp
    rcases (mem_boundary_annulus_iff hc z u).1 hb with rfl | rfl
    exacts [(hends z).1.2 hyp, (hends z).2.2 hyp]
  exact mem_interior_connectedComponentIn hy hyC

/-- A component whose blocks have no marked point and that is not of negative Euler
characteristic is a solid torus, spanned by no discs. -/
theorem spans_empty_of_forall_unmarked (hX : IsPared P) (hC : IsFibredSubmanifold P C) {x : X}
    (hx : x ∈ C) {b k : ℕ} (B : Blocks P (connectedComponentIn C x) b k)
    (hm : ¬ ∃ r, (B.marked r).Nonempty) (hk : k ≤ b) :
    Spans P (connectedComponentIn C x) ∅ ∧ k = b := by
  classical
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  have hmX : ¬ (interior (connectedComponentIn C x) ∩ (TopManifold.boundary 3 X \ P)).Nonempty :=
    fun h => hm (B.exists_marked_iff.2 h)
  clear hm
  set W := connectedComponentIn C x
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    obtain ⟨r, -⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset (mem_connectedComponentIn hx))
    exact (h ▸ r).elim0
  obtain ⟨k', B', hk'⟩ := Blocks.exists_single isPreconnected_connectedComponentIn B
  have hm' : ¬ ∃ r, (B'.marked r).Nonempty := fun h => hmX (B'.exists_marked_iff.1 h)
  obtain rfl | rfl : k' = 0 ∨ k' = 1 := by omega
  · exfalso
    have hinj : Function.Injective (B'.block 0) := fun p p' h =>
      (B'.eq_of_notMem_arc h fun j => j.1.elim0).2
    let e := ((B'.block 0).continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
    have hrange : range (B'.block 0) = W :=
      Subset.antisymm (range_subset_iff.2 fun p => B'.block_mem 0 p) fun y hy => by
        obtain ⟨r, hr⟩ := mem_iUnion.1 (B'.iUnion_range.symm.subset hy)
        rwa [Subsingleton.elim r 0] at hr
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      Metric.contractibleSpace_closedBall zero_le_one
    have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    have : ContractibleSpace ↥W :=
      (e.trans (Homeomorph.setCongr hrange)).symm.contractibleSpace
    obtain ⟨hcl, -, -, 𝒜, h𝒜, -, hfr⟩ := hC
    obtain ⟨z, hz, harc⟩ := B'.freeRim_nonempty 0
    have hyW : B'.block 0 (z, 0) ∈ W := B'.block_mem _ _
    have hy : B'.block 0 (z, 0) ∉ interior W :=
      B'.notMem_interior 0 z hz harc (fun h => hm' ⟨0, z, h⟩) 0
    have hyC : B'.block 0 (z, 0) ∈ frontier C := by
      rw [hcl.frontier_eq]
      exact ⟨connectedComponentIn_subset _ _ hyW,
        fun h => hy (mem_interior_connectedComponentIn hyW h)⟩
    obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1 (hfr ▸ hyC)
    have hAW := subset_component_of_mem (isPreconnected_of_isEssentialAnnulus (h𝒜 A hA))
      (fun a ha => hcl.frontier_subset (hfr ▸ mem_iUnion₂.2 ⟨A, hA, ha⟩)) hyA hyW
    obtain ⟨c, hc, rfl, -, hinjA, -⟩ := h𝒜 A hA
    exact not_range_subset_of_simplyConnected
      (a := ⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩)
      (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hinjA (B := W) hAW
  · refine ⟨?_, by omega⟩
    have h := B'.spans_image_rectangle ∅ (by simp) (by simp)
      (fun i _ => Subsingleton.elim _ _) fun r =>
        ⟨0, ⟨Finset.notMem_empty _, Subsingleton.elim _ _⟩, fun i _ => Subsingleton.elim _ _⟩
    simpa using h

omit [T2Space X] in
/-- The kept rectangles that are squares of a family are essential. -/
theorem isEssentialProductDisc_rectangle {b k : ℕ} {W : Set X} (B : Blocks P W b k) {l : ℕ}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    {keep : Finset (Fin k)} (hkeep' : ∀ e ∈ keep, ∃ j, B.rectangle e = range (q j)) :
    ∀ e ∈ keep, IsEssentialProductDisc P (B.rectangle e) := fun e he => by
  obtain ⟨j, hj⟩ := hkeep' e he
  exact hj ▸ (H.square j).2.1

/-- Kept rectangles that are squares do not separate. -/
theorem isPreconnected_compl_rectangles {b k : ℕ} {W : Set X} (B : Blocks P W b k) {l : ℕ}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) {keep : Finset (Fin k)}
    (hkeep' : ∀ e ∈ keep, ∃ j, B.rectangle e = range (q j)) :
    IsPreconnected (⋃ e ∈ keep, B.rectangle e)ᶜ := by
  convert H.isPreconnected_compl_biUnion hsep {j | ∃ e ∈ keep, B.rectangle e = range (q j)}
    using 2
  ext y
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hy⟩
    obtain ⟨j, hj⟩ := hkeep' e he
    exact ⟨j, ⟨e, he, hj⟩, hj ▸ hy⟩
  · rintro ⟨j, ⟨e, he, hj⟩, hy⟩
    exact ⟨e, he, hj ▸ hy⟩

omit [T2Space X] in
/-- All squares being among the kept rectangles and only they, there are as many. -/
theorem card_keep_eq {b k : ℕ} {W : Set X} (B : Blocks P W b k) {l : ℕ}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    {keep : Finset (Fin k)} (hkeep : ∀ j, ∃ e ∈ keep, B.rectangle e = range (q j))
    (hkeep' : ∀ e ∈ keep, ∃ j, B.rectangle e = range (q j)) : keep.card = l := by
  classical
  have himage : keep.image B.rectangle = Finset.univ.image fun j => range (q j) := by
    ext Q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, he, hQ⟩ => (hkeep' e he).imp fun j hj => hj.symm.trans hQ,
      fun ⟨j, hQ⟩ => (hkeep j).imp fun e he => ⟨he.1, he.2.trans hQ⟩⟩
  have hinj : Function.Injective fun j => range (q j) := fun i j hij => by_contra fun hne =>
    disjoint_left.1 (H.disjoint (i := Sum.inr i) (j := Sum.inr j) (by simpa using hne))
      (mem_range_self ((0, 0) : I × I))
      ((show range (q i) = range (q j) from hij).subset (mem_range_self _))
  have h := congrArg Finset.card himage
  rwa [Finset.card_image_of_injective _ B.rectangle_injective,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h

/-- **Spanning a component.**  A bundle component given as blocks with the squares in it as kept
rectangles is spanned through them by `-χ` discs, unless it is the whole manifold and the squares
number `1 - χ`. -/
theorem exists_spans_of_blocks (hX : IsPared P) (hC : IsFibredSubmanifold P C) {x : X}
    (hx : x ∈ C) {b k : ℕ} (B : Blocks P (connectedComponentIn C x) b k) (keep : Finset (Fin k))
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    {l : ℕ} {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hkeep : ∀ j, range (q j) ⊆ connectedComponentIn C x →
      ∃ e ∈ keep, B.rectangle e = range (q j))
    (hkeep' : ∀ e ∈ keep, ∃ j, B.rectangle e = range (q j))
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ)
    (hne : connectedComponentIn C x ≠ univ ∨ (l : ℤ) ≠ 1 - eulerCharacteristic X)
    (hpar : eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
      (connectedComponentIn C x ∩ parabolic P).Nonempty) :
    ∃ E, Spans P (connectedComponentIn C x) E ∧
      (∀ j, range (q j) ⊆ connectedComponentIn C x → range (q j) ∈ E) ∧
      (E.card : ℤ) = -eulerCharacteristic ↥(connectedComponentIn C x) := by
  have := hX.connectedSpace
  have hχ := B.eulerCharacteristic_eq
  by_cases hm : ∃ r, (B.marked r).Nonempty
  · obtain ⟨E, hE, hEk, hEc⟩ := B.exists_spans hX.isManifold hX.subset_boundary
      isPreconnected_connectedComponentIn
      (exists_homotopic_const_of_isPi1Injective
        (isPi1Injective_component_of_isFibredSubmanifold hX.isManifold hC x)) hm keep hend
      (isEssentialProductDisc_rectangle B H hkeep')
      (isPreconnected_compl_rectangles B H hsep hkeep') (by
        by_cases hW : connectedComponentIn C x = univ
        · refine Or.inr fun h => hne.resolve_left (not_not.2 hW) ?_
          have hc := card_keep_eq B H (fun j => hkeep j (hW ▸ subset_univ _)) hkeep'
          rw [← eulerCharacteristic_eq_of_homeomorph
            ((Homeomorph.setCongr hW).trans (Homeomorph.Set.univ X)), hχ]
          omega
        · exact Or.inl hW)
    refine ⟨E, hE, fun j hj => ?_, by omega⟩
    obtain ⟨e, he, hej⟩ := hkeep j hj
    exact hej ▸ hEk e he
  · have hkb : k ≤ b := by
      by_contra h
      obtain ⟨y, hy, hyp⟩ := hpar (by omega)
      obtain ⟨y', hy', hy''⟩ := mem_closure_iff.1 hyp _ isOpen_interior
        (mem_interior_component_of_mem_parabolic hX hC hy hyp)
      exact hm (B.exists_marked_iff.2 ⟨y', hy', hy''⟩)
    obtain ⟨h1, h2⟩ := spans_empty_of_forall_unmarked hX hC hx B hm hkb
    refine ⟨∅, h1, fun j hj => ?_, by rw [hχ, Finset.card_empty]; omega⟩
    obtain ⟨e, he, -⟩ := hkeep j hj
    exact absurd ⟨_, _, hend e he false 0 (Or.inl rfl)⟩ hm

/-- **Spanning the whole manifold.**  A whole manifold given as blocks with squares, `1 - χ` in
number, as the kept rectangles is spanned by the squares. -/
theorem exists_spans_univ_of_blocks (hX : IsPared P) {b k : ℕ} (B : Blocks P (univ : Set X) b k)
    (keep : Finset (Fin k))
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    {l : ℕ} {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hkeep : ∀ j, ∃ e ∈ keep, B.rectangle e = range (q j))
    (hkeep' : ∀ e ∈ keep, ∃ j, B.rectangle e = range (q j))
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) (hl : (l : ℤ) = 1 - eulerCharacteristic X) :
    ∃ F : Finset (Set X), Spans P univ F ∧ (∀ j, range (q j) ∈ F) ∧ F.card = l := by
  classical
  have := hX.connectedSpace
  have hc := card_keep_eq B H hkeep hkeep'
  have hχ := B.eulerCharacteristic_eq
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at hχ
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨r, -⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset (mem_univ x))
  refine ((B.exists_spans_or_prism hX.isManifold hX.subset_boundary isPreconnected_univ
    (fun γ h => ?_) (B.exists_marked_of_eq_univ r rfl) keep hend
    (isEssentialProductDisc_rectangle B H hkeep')
    (isPreconnected_compl_rectangles B H hsep hkeep')).resolve_left ?_).elim
    fun _ h => ⟨keep.image B.rectangle, h.1, fun j => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h
    let r : C(X, ↥(univ : Set X)) := ⟨fun p => ⟨p, mem_univ p⟩, by fun_prop⟩
    exact ⟨r y, (ContinuousMap.Homotopic.refl r).comp hy⟩
  · rintro ⟨E, -, hEk, hEc⟩
    have hsub : keep.image B.rectangle ⊆ E := fun Q hQ => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hQ
      exact hEk e he
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ B.rectangle_injective] at this
    omega
  · obtain ⟨e, he, hej⟩ := hkeep j
    exact Finset.mem_image.2 ⟨e, he, hej⟩
  · rw [Finset.card_image_of_injective _ B.rectangle_injective, hc]

end SkeinStructure.Guts

end
