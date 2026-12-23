/-
The loops of a bundle component have the words of the closed walks through the gaps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Joins
import Canon.Knot.StateSurfaceGuts.Proofs.BundleCount.Walks

/-!
# Loops and closed walks

In a submanifold that realises the chords, each walk through the gaps is the word of a path.  The
paths of a bundle component have the words of such walks, and the word of a loop determines its
class.  So the fundamental group of the component is the group of the closed walks.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.gapLoops`: the words of the closed walks.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_path_of_gapWalk`: walks are words of paths.
* `SkeinStructure.Guts.DiscSystem.gapWalk_of_path`: paths of a bundle component are walks.
* `SkeinStructure.Guts.DiscSystem.nonempty_mulEquiv_gapLoops`: the group of a bundle component.
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A pair of faces on a walk that leads away is that of a strip. -/
theorem exists_stripFaces_eq (hX : IsPared P) (hD : D.IsPrime) {v w : Set (Set X)}
    {g : FreeGroup (Fin m)} (h : D.GapWalk v w g) {x : X} (hx : x ∈ parabolic P ∩ D.cut)
    (hv : D.stripFaces x = v) : ∃ y ∈ parabolic P ∩ D.cut, D.stripFaces y = w := by
  rcases h.eq_or_mem_range with rfl | ⟨-, ⟨⟨_, ⟨i, j⟩, rfl⟩, rfl⟩ | ⟨⟨_, ⟨i, j⟩, rfl⟩, rfl⟩⟩
  · exact ⟨x, hx, hv⟩
  · exact ⟨_, ⟨(slab_gapArc_mem i j 0 _).1, side_mem_cut i false _⟩,
      stripFaces_side_gapArc hX hD i false j 0⟩
  · exact ⟨_, ⟨(slab_gapArc_mem i j 0 _).1, side_mem_cut i true _⟩,
      stripFaces_side_gapArc hX hD i true j 0⟩

/-- **Walks through the gaps are words of paths** in a submanifold that realises the chords. -/
theorem exists_path_of_gapWalk (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C) (hr : Realises D C)
    {v w : Set (Set X)} {g : FreeGroup (Fin m)} (h : D.GapWalk v w g) {x y : X}
    (hx : x ∈ parabolic P ∩ D.cut) (hy : y ∈ parabolic P ∩ D.cut) (hv : D.stripFaces x = v)
    (hw : D.stripFaces y = w) : ∃ γ : Path x y, (∀ t, γ t ∈ C) ∧ D.word γ = g := by
  have hpar := parabolic_subset_of_realises hX hP hm hD h2 hC hr
  have hjoin : ∀ {x y : X}, x ∈ parabolic P ∩ D.cut → y ∈ parabolic P ∩ D.cut →
      D.stripFaces x = D.stripFaces y → ∃ γ : Path x y, (∀ t, γ t ∈ C) ∧ D.word γ = 1 :=
    fun hx hy h => by
      obtain ⟨γ, hγ⟩ := joinedIn_of_stripFaces_eq hX hP hm hD h2 hC hr hx hy h
      refine ⟨γ, fun t => (hγ t).1, D.word_eq_one_of_forall_notMem γ fun t ht => ?_⟩
      obtain ⟨i, q, hq : q.2 = 0, e⟩ := mem_iUnion.1 ht
      exact (hγ t).2 i ⟨q, by simp [hq], e⟩
  induction h generalizing x y with
  | refl v => exact hjoin hx hy (hv.trans hw.symm)
  | edge e =>
    obtain ⟨_, ⟨i, j⟩, rfl⟩ := e
    have hg : ∀ b, D.side i b (D.gapArc i j 0) ∈ parabolic P ∩ D.cut := fun b =>
      ⟨(slab_gapArc_mem i j 0 _).1, side_mem_cut i b _⟩
    obtain ⟨γ, hγ, hγw⟩ := hjoin hx (hg false)
      (hv.trans (stripFaces_side_gapArc hX hD i false j 0).symm)
    obtain ⟨δ, hδ, hδw⟩ := hjoin (hg true) hy
      ((stripFaces_side_gapArc hX hD i true j 0).trans hw.symm)
    let η : Path (D.side i false (D.gapArc i j 0)) (D.side i true (D.gapArc i j 0)) :=
      (Path.segment (height false) (height true)).map
        ((D.isOpenEmbedding_slab i).continuous.comp (continuous_const.prodMk continuous_id) :
          Continuous fun t : ℝ => D.slab i (D.gapArc i j 0, t))
    have hη : D.word η = FreeGroup.of i := by
      rw [word, D.crossings.hol_eq_of_forall_mem (some i) η fun s => ⟨_, rfl⟩, side, side,
        crossings_g_slab, crossings_g_slab]
      norm_num [height]
    refine ⟨(γ.trans η).trans δ, range_subset_iff.1 ?_, by
      rw [D.word_trans, D.word_trans, hγw, hη, hδw, one_mul, mul_one]⟩
    rw [Path.trans_range, Path.trans_range]
    exact union_subset (union_subset (range_subset_iff.2 hγ) (range_subset_iff.2 fun t =>
      hpar (slab_gapArc_mem i j 0 _).1)) (range_subset_iff.2 hδ)
  | symm h ih =>
    obtain ⟨γ, hγ, hw⟩ := ih hy hx hw hv
    exact ⟨γ.symm, fun t => hγ _, by rw [D.word_symm, hw]⟩
  | trans h h' ih ih' =>
    obtain ⟨z, hz, hzv⟩ := exists_stripFaces_eq hX hD h hx hv
    obtain ⟨γ, hγ, hγw⟩ := ih hx hz hv hzv
    obtain ⟨δ, hδ, hδw⟩ := ih' hz hy hzv hw
    refine ⟨γ.trans δ, fun t => ?_, by rw [D.word_trans, hγw, hδw]⟩
    rw [Path.trans_apply]
    split_ifs
    exacts [hγ _, hδ _]

/-- The fundamental group of an injective set is the group of the words of its loops. -/
theorem nonempty_mulEquiv_of_word [PathConnectedSpace X] {W : Set X} (hinj : IsPi1Injective W)
    (x : ↥W) {H : Subgroup (FreeGroup (Fin m))}
    (hH : ∀ γ : Path (x : X) x, (∀ t, γ t ∈ W) → D.word γ ∈ H)
    (hH' : ∀ g ∈ H, ∃ γ : Path (x : X) x, (∀ t, γ t ∈ W) ∧ D.word γ = g) :
    Nonempty (FundamentalGroup ↥W x ≃* H) := by
  let val : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let Φ : FundamentalGroup ↥W x →* FreeGroup (Fin m) := MonoidHom.mk'
    (fun q => (D.crossings.holHom x (MulOpposite.op (FundamentalGroup.map val x q)))⁻¹)
    fun a b => by rw [map_mul, MulOpposite.op_mul, map_mul, mul_inv_rev]
  have hmem : ∀ q, Φ q ∈ H := fun q => by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    exact inv_mem (hH _ fun t => (γ t).2)
  refine ⟨MulEquiv.ofBijective (Φ.codRestrict H hmem) ⟨fun a b hab => hinj x ?_, fun g => ?_⟩⟩
  · have e : Φ a = Φ b := congrArg Subtype.val hab
    induction a using Path.Homotopic.Quotient.ind with | mk p =>
    induction b using Path.Homotopic.Quotient.ind with | mk q =>
    exact Path.Homotopic.Quotient.eq.2 (D.homotopic_of_word_eq (inv_injective e))
  · obtain ⟨γ, hγ, hw⟩ := hH' g⁻¹ (inv_mem g.2)
    let δ : Path x x :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), Subtype.ext ?_⟩
    show (D.word (δ.map val.continuous))⁻¹ = g
    rw [word_congr (γ := δ.map val.continuous) (γ' := γ) fun t => rfl, hw, inv_inv]

variable (D) in
/-- The words of the closed walks at a pair of faces. -/
def gapLoops (v : Set (Set X)) : Subgroup (FreeGroup (Fin m)) :=
  FurtherTheory.LabelledWalk.loops (fun e : D.gapEdges => e.1.2.1) (fun e => e.1.2.2)
    (fun e => e.1.1) v

/-- A path of a bundle component between strips has the word of a walk. -/
theorem gapWalk_of_path (hX : IsPared P) (hD : D.IsPrime) (hC : D.IsNormalFibred C)
    (hfacial : ∀ (c d : D.Chord) (b e : Bool), IsFacial d → Partner c b d e →
      (∃ d₀ e₀, Partner c (!b) d₀ e₀) → IsFacial c) {x : X}
    (hx : x ∈ intervalBundlePart P C) {a a' : X} (γ : Path a a')
    (hγ : ∀ t, γ t ∈ connectedComponentIn C x) (ha : a ∈ parabolic P ∩ D.cut)
    (ha' : a' ∈ parabolic P ∩ D.cut) :
    D.GapWalk (D.stripFaces a) (D.stripFaces a') (D.word γ) := by
  have := hX.compactSpace
  have hm : ∀ {u : X}, u ∈ D.cut → u ∉ D.middle := fun hu h => by
    obtain ⟨i, q, hq : q.2 = 0, e⟩ := mem_iUnion.1 h
    exact hu i ⟨q, by simp [hq], e⟩
  have h := gapWalk_of_generated hX hD (hC.generated_of_path hD (hasPairedStrips_sameStrip hX hD)
    hfacial rfl (fun p hp => hD.encard_regionFaces_le hX.isClosed hx.2
      (isClosed_component hC.isFibred.1 x).isCompact
      (fun p hp => hC.isPathConnected_region hX rfl hp) hp)
    (disjoint_parabolic_frontier hX hC.isFibred) γ hγ ha.1 ha'.1 (hm ha.2) (hm ha'.2))
  rwa [pushedFaces_eq_stripFaces ha, pushedFaces_eq_stripFaces ha'] at h

/-- **The group of a bundle component is that of the closed walks** at the faces of a strip in
it. -/
theorem nonempty_mulEquiv_gapLoops (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C) (hr : Realises D C)
    (hfacial : ∀ (c d : D.Chord) (b e : Bool), IsFacial d → Partner c b d e →
      (∃ d₀ e₀, Partner c (!b) d₀ e₀) → IsFacial c) {x : X}
    (hx : x ∈ intervalBundlePart P C) {a : X} (ha : a ∈ connectedComponentIn C x)
    (hap : a ∈ parabolic P ∩ D.cut) :
    Nonempty (FundamentalGroup ↥(connectedComponentIn C x) ⟨a, ha⟩ ≃*
      D.gapLoops (D.stripFaces a)) := by
  have := hX.connectedSpace
  have := hX.isManifold.pathConnectedSpace
  refine nonempty_mulEquiv_of_word (D := D)
    (isPi1Injective_component_of_isFibredSubmanifold hX.isManifold hC.isFibred x) ⟨a, ha⟩
    (fun γ hγ => gapWalk_of_path hX hD hC hfacial hx γ hγ hap hap) fun g hg => ?_
  obtain ⟨γ, hγ, hw⟩ := exists_path_of_gapWalk hX hP hm hD h2 hC hr hg hap hap rfl rfl
  exact ⟨γ, fun t => (connectedComponentIn_eq ha).symm.subset
    ((isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 hγ) (mem_range_self t)), hw⟩

end SkeinStructure.Guts.DiscSystem

end
