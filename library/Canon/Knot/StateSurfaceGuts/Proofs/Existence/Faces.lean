/-
The faces of a disc system are discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CutBalls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Crossing
import Canon.Lemmas.SkeinStructure.Guts.SphereSurfaces
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Manifold3.CharacteristicSubmanifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.TietzeExtension

/-!
# The faces are discs

A face of a disc system of an incompressible pair, each disc with an edge, lies on the sphere
of its ball.  Beside
an edge it is a product of the edge with a half-open interval, so it is a surface.  A loop in it
is null-homotopic in the ball, so in `P`; a map of the face to the punctured plane extends to
`P`, the face meeting the closure of the rest in edges only; so it has a logarithm, the face does
not separate the sphere, and it is a closed disc.

## Main results

* `SkeinStructure.Guts.DiscSystem.isTopologicalManifold_face`: a face is a surface.
* `SkeinStructure.Guts.DiscSystem.mem_boundary_face_of_side`: the edges beside a face lie on its
  boundary.
* `SkeinStructure.Guts.DiscSystem.exists_disc_face`: a face is a closed disc.
-/

open Set Topology Metric Filter TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A face lies in `P` and in the balls. -/
theorem face_subset (x : X) : D.face x ⊆ P ∩ D.cut :=
  connectedComponentIn_subset _ _

/-- A face is closed. -/
theorem isClosed_face (hP : IsClosed P) (x : X) : IsClosed (D.face x) := by
  by_cases hx : x ∈ P ∩ D.cut
  · refine isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) ?_)
    exact closure_minimal (face_subset x) (hP.inter isClosed_cut)
  · rw [face, connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- The parameters of an edge are at most half a turn apart, so they give one point each. -/
theorem rimPoint_injOn (i : Fin m) (j : Fin (D.sides i)) :
    InjOn rimPoint (Icc (Real.pi * (2 * (j : ℕ)) / D.sides i)
      (Real.pi * (2 * (j : ℕ) + 1) / D.sides i)) := by
  intro θ hθ θ' hθ' e
  have hk : (1 : ℝ) ≤ D.sides i := Nat.one_le_cast.2 j.pos
  have hle : Real.pi / D.sides i ≤ Real.pi := div_le_self Real.pi_pos.le hk
  have hd : Real.pi * (2 * (j : ℕ) + 1) / D.sides i =
      Real.pi * (2 * (j : ℕ)) / D.sides i + Real.pi / D.sides i := by ring
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Subtype.ext (Subtype.ext_iff.1 e :) :
    Circle.exp θ = Circle.exp θ')
  rcases lt_trichotomy l 0 with h | rfl | h
  · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, Real.pi_pos]
  · simpa using hl
  · have : (1 : ℝ) ≤ l := by exact_mod_cast h
    nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, Real.pi_pos]

variable (D) in
/-- The band of `P` above the edge `j` beside the disc, up to height two. -/
def edgeBand (i : Fin m) (b : Bool) (j : Fin (D.sides i)) : C(I × I, X) where
  toFun p := D.slab i (rimPoint (Real.pi * (2 * (j : ℕ) + p.1) / D.sides i),
    height b * (1 + (p.2 : ℝ)))
  continuous_toFun := (D.isOpenEmbedding_slab i).continuous.comp
    (((continuous_rimPoint.comp (by fun_prop)).prodMk (by fun_prop)))

/-- The parameter of a band runs over the edge. -/
theorem edgeBand_param_mem {i : Fin m} (j : Fin (D.sides i)) (s : I) :
    Real.pi * (2 * (j : ℕ) + s) / D.sides i ∈ Icc (Real.pi * (2 * (j : ℕ)) / D.sides i)
      (Real.pi * (2 * (j : ℕ) + 1) / D.sides i) :=
  ⟨by gcongr; linarith [s.2.1], by gcongr; exact s.2.2⟩

/-- A band is embedded. -/
theorem isEmbedding_edgeBand [T2Space X] (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    IsEmbedding (D.edgeBand i b j) := by
  refine ((D.edgeBand i b j).continuous.isClosedEmbedding fun p q e => ?_).isEmbedding
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab i).injective e)
  have e1' := D.rimPoint_injOn i j (edgeBand_param_mem j p.1) (edgeBand_param_mem j q.1) e1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have hk : (D.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
    field_simp at e1'
    linarith
  · cases b <;> simp [height] at e2 <;> linarith

/-- A band lies in the face of its edge. -/
theorem range_edgeBand_subset (i : Fin m) (b : Bool) (j : Fin (D.sides i))
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edgeArc i j) :
    range (D.edgeBand i b j) ⊆ D.face (D.side i b z) := by
  have hsub : range (D.edgeBand i b j) ⊆ P ∩ D.cut := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(D.slab_mem_iff i _).2
      (edgeArc_subset_edges i j ⟨_, edgeBand_param_mem j p.1, rfl⟩), ?_⟩
    refine (slab_mem_cut_iff i _).2 ?_
    have := p.2.2.1
    cases b <;> simp [height] <;> intros <;> linarith
  refine (isPreconnected_range (D.edgeBand i b j).continuous).subset_connectedComponentIn ?_ hsub
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  refine ⟨(⟨θ * D.sides i / Real.pi - 2 * (j : ℕ), ?_, ?_⟩, 0), ?_⟩
  · have h1 := hθ.1
    rw [div_le_iff₀ hk] at h1
    rw [sub_nonneg, le_div_iff₀ Real.pi_pos]
    linarith
  · have h2 := hθ.2
    rw [le_div_iff₀ hk] at h2
    rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
    linarith
  · simp only [edgeBand, ContinuousMap.coe_mk, side, Icc.coe_zero, add_zero, mul_one]
    congr 3
    field_simp
    ring

/-- The lower part of the square. -/
abbrev lowBand : Set (I × I) :=
  {p | (p.2 : ℝ) < 1}

/-- **Beside an edge a face is the band above the edge.** -/
theorem exists_bandChart [T2Space X] (x : X) {i : Fin m} {b : Bool}
    {j : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edgeArc i j)
    (hx : D.side i b z ∈ D.face x) :
    ∃ f : lowBand → D.face x, IsOpenEmbedding f ∧
      ∀ p : lowBand, (f p : X) = D.edgeBand i b j p := by
  have hF : D.face x = D.face (D.side i b z) := connectedComponentIn_eq hx
  let f : lowBand → D.face x := fun p =>
    ⟨D.edgeBand i b j p, hF ▸ range_edgeBand_subset i b j hz (mem_range_self _)⟩
  refine ⟨f, ⟨((isEmbedding_edgeBand i b j).comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩,
    fun p => rfl⟩
  -- the slab beside the disc, off the other edges
  have hopen : IsOpen (D.slab i '' {p | (0 < height b * p.2 ∧ height b * p.2 < 2) ∧
      p.1 ∉ ⋃ j' ∈ {j' | j' ≠ j}, D.edgeArc i j'}) :=
    (D.isOpenEmbedding_slab i).isOpenMap _
      (((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
        (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)).inter
        (((toFinite _).isClosed_biUnion fun j' _ =>
          isClosed_edgeArc i j').isOpen_compl.preimage continuous_fst))
  convert hopen.preimage (continuous_subtype_val : Continuous fun y : D.face x => (y : X)) using 1
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨⟨⟨s, u⟩, hu⟩, e⟩
    refine ⟨(_, _), ⟨?_, fun h => ?_⟩, congrArg Subtype.val e⟩
    · have := u.2.1
      have hu' : (u : ℝ) < 1 := hu
      cases b <;> simp [height] <;> constructor <;> linarith
    · obtain ⟨j', hne, hj'⟩ := mem_iUnion₂.1 h
      exact hne (eq_of_mem_edgeArc hj' ⟨_, edgeBand_param_mem j s, rfl⟩)
  · rintro ⟨⟨w, t⟩, ⟨⟨ht0, ht2⟩, hw⟩, rfl : D.slab i (w, t) = y⟩
    have hyPc := face_subset x hy
    have hwe : w ∈ D.edges i := (D.slab_mem_iff i _).1 hyPc.1
    have ht1 : 1 ≤ height b * t := by
      have h := (slab_mem_cut_iff i (w, t)).1 hyPc.2
      simp only [mem_Ioo, not_and_or, not_lt] at h
      cases b <;> simp [height] at h ht0 ⊢ <;> rcases h with h | h <;> linarith
    obtain ⟨j', θ, hθ, rfl⟩ := exists_mem_edgeArc hwe j.pos.ne'
    obtain rfl : j = j' := by
      by_contra hne
      exact hw (mem_iUnion₂.2 ⟨j', Ne.symm hne, θ, hθ, rfl⟩)
    have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
    refine ⟨⟨(⟨θ * D.sides i / Real.pi - 2 * (j : ℕ), ?_, ?_⟩,
      ⟨height b * t - 1, by linarith, by linarith⟩), show height b * t - 1 < 1 by linarith⟩, ?_⟩
    · have h1 := hθ.1
      rw [div_le_iff₀ hk] at h1
      rw [sub_nonneg, le_div_iff₀ Real.pi_pos]
      linarith
    · have h2 := hθ.2
      rw [le_div_iff₀ hk] at h2
      rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
      linarith
    · refine Subtype.ext ?_
      show D.slab i _ = _
      congr 1
      refine Prod.ext ?_ ?_
      · simp only
        congr 1
        field_simp
        ring
      · cases b <;> simp [height]

/-- The lower part of the square is a surface. -/
theorem isTopologicalManifold_lowBand : IsTopologicalManifold 2 lowBand :=
  (isTopologicalManifold_unitInterval.prod_one isTopologicalManifold_unitInterval).of_isOpen
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- A point of a face on no side has a neighbourhood in `P` within the face. -/
theorem face_mem_nhdsWithin_of_notMem_side [T2Space X] {x y : X} (hy : y ∈ D.face x)
    (hs : ∀ i b z, D.side i b z ≠ y) : D.face x ∈ 𝓝[P] y := by
  have hyc := face_subset x hy
  have hcut : D.cut ∈ 𝓝 y := cut_mem_nhds fun i hi => by
    obtain ⟨b, z, e⟩ := exists_side_eq_of_mem hyc.2 hi
    exact hs i b z e
  have h := D.face_mem_nhdsWithin y hyc.1 hyc.2
  rw [show D.face x = connectedComponentIn (P ∩ D.cut) y from connectedComponentIn_eq hy]
  exact nhdsWithin_le_iff.2 (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hcut)) h

/-- **A face is a surface.** -/
theorem isTopologicalManifold_face [T2Space X] (x : X)
    (hk : ∀ i b z, D.side i b z ∈ D.face x → D.sides i ≠ 0)
    (hP2 : IsTopologicalManifold 2 ↥P) : IsTopologicalManifold 2 ↥(D.face x) := by
  have := hP2.secondCountableTopology
  have hsub : D.face x ⊆ P := fun y hy => (face_subset x hy).1
  have := (IsEmbedding.inclusion hsub).secondCountableTopology
  refine isTopologicalManifold_of_forall_exists_chart fun ⟨y, hy⟩ => ?_
  by_cases hs : ∃ i b z, D.side i b z = y
  · obtain ⟨i, b, z, rfl⟩ := hs
    have hze : z ∈ D.edges i := (D.slab_mem_iff i _).1 (face_subset x hy).1
    obtain ⟨j, hj⟩ := exists_mem_edgeArc hze (hk i b z hy)
    obtain ⟨f, hf, hfv⟩ := exists_bandChart x hj hy
    obtain ⟨θ, hθ, rfl⟩ := hj
    obtain ⟨p, hp⟩ : (⟨_, hy⟩ : D.face x) ∈ range f := by
      have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
      refine ⟨⟨(⟨θ * D.sides i / Real.pi - 2 * (j : ℕ), ?_, ?_⟩, 0),
        show ((0 : I) : ℝ) < 1 by simp⟩, ?_⟩
      · have h1 := hθ.1
        rw [div_le_iff₀ hk] at h1
        rw [sub_nonneg, le_div_iff₀ Real.pi_pos]
        linarith
      · have h2 := hθ.2
        rw [le_div_iff₀ hk] at h2
        rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
        linarith
      · refine Subtype.ext ((hfv _).trans ?_)
        simp only [edgeBand, ContinuousMap.coe_mk, side, Icc.coe_zero, add_zero, mul_one]
        congr 3
        field_simp
        ring
    obtain ⟨Φ, hΦ⟩ := isTopologicalManifold_lowBand.exists_halfSpace_chart p
    obtain ⟨Φ', h, -⟩ := exists_chart_of_isOpenEmbedding hf (S := univ) (T := univ) Φ hΦ
      (by simp [Φ.image_source_eq_target])
    exact ⟨Φ', hp ▸ h⟩
  · push Not at hs
    obtain ⟨U, hU, hyU, hUF⟩ :=
      mem_nhdsWithin.1 (face_mem_nhdsWithin_of_notMem_side hy hs)
    let V : Set P := Subtype.val ⁻¹' U
    let f : V → D.face x := fun v => ⟨v.1.1, hUF ⟨v.2, v.1.2⟩⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩
      convert hU.preimage (continuous_subtype_val : Continuous fun w : D.face x => (w : X))
        using 1
      ext w
      exact ⟨fun ⟨v, e⟩ => e ▸ v.2, fun hw => ⟨⟨⟨w.1, hsub w.2⟩, hw⟩, rfl⟩⟩
    obtain ⟨Φ, hΦ⟩ := (hP2.of_isOpen (hU.preimage continuous_subtype_val :
      IsOpen V)).exists_halfSpace_chart ⟨⟨y, hsub hy⟩, hyU⟩
    obtain ⟨Φ', h, -⟩ := exists_chart_of_isOpenEmbedding hf (S := univ) (T := univ) Φ hΦ
      (by simp [Φ.image_source_eq_target])
    exact ⟨Φ', h⟩

/-- **The edges beside a face lie on its boundary.** -/
theorem mem_boundary_face_of_side [T2Space X] (x : X) {i : Fin m} {b : Bool}
    {j : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edgeArc i j)
    (hx : D.side i b z ∈ D.face x) :
    (⟨_, hx⟩ : D.face x) ∈ boundary 2 ↥(D.face x) := by
  obtain ⟨f, hf, hfv⟩ := exists_bandChart x hz hx
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hmem : θ * D.sides i / Real.pi - 2 * (j : ℕ) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := hθ
    rw [div_le_iff₀ hk] at h1
    rw [le_div_iff₀ hk] at h2
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, le_div_iff₀ Real.pi_pos]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
      linarith
  let p : lowBand := ⟨(⟨_, hmem⟩, 0), show ((0 : I) : ℝ) < 1 by simp⟩
  have hp : f p = ⟨_, hx⟩ := by
    refine Subtype.ext ((hfv _).trans ?_)
    simp only [p, edgeBand, ContinuousMap.coe_mk, side, Icc.coe_zero, add_zero, mul_one]
    congr 3
    field_simp
    ring
  have hV : IsOpen lowBand :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  rw [← hp, mem_boundary_iff_of_isOpenEmbedding hf,
    ← mem_boundary_iff_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal,
    isTopologicalManifold_unitInterval.boundary_prod_unitInterval]
  exact Or.inr (Or.inl rfl)

/-- The arc of an edge beside a side is logarithmically trivial. -/
theorem isLogTrivial_side_edgeArc [T2Space X] (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    Jordan.IsLogTrivial (D.side i b '' D.edgeArc i j) := by
  rw [edgeArc, image_image]
  exact Jordan.isLogTrivial_image isCompact_Icc (convex_Icc _ _)
    ((continuous_side i b).comp continuous_rimPoint).continuousOn
    fun θ hθ θ' hθ' e => D.rimPoint_injOn i j hθ hθ' (side_inj e).2

/-- **A map of a face to the punctured plane extends to `P`.** -/
theorem exists_extension_face [T2Space X] [CompactSpace X] (hP : IsClosed P) {x : X} {φ : X → ℂ}
    (hk : ∀ i b z, D.side i b z ∈ D.face x → D.sides i ≠ 0) (hφ : ContinuousOn φ (D.face x))
    (hφ0 : ∀ y ∈ D.face x, φ y ≠ 0) :
    ∃ g : X → ℂ, ContinuousOn g P ∧ (∀ y ∈ P, g y ≠ 0) ∧ EqOn g φ (D.face x) := by
  classical
  let s : Finset (Σ i : Fin m, Bool × Fin (D.sides i)) :=
    Finset.univ.filter fun a => D.side a.1 a.2.1 '' D.edgeArc a.1 a.2.2 ⊆ D.face x
  let A : Set X := ⋃ a ∈ s, D.side a.1 a.2.1 '' D.edgeArc a.1 a.2.2
  have hAF : A ⊆ D.face x := iUnion₂_subset fun a ha => (Finset.mem_filter.1 ha).2
  have hAc : IsClosed A := s.finite_toSet.isClosed_biUnion fun a _ =>
    ((isClosed_edgeArc a.1 a.2.2).isCompact.image (continuous_side _ _)).isClosed
  -- a logarithm on the edges
  have key : ∀ t ⊆ s,
      ContinuousLog.HasLogOn φ (⋃ a ∈ t, D.side a.1 a.2.1 '' D.edgeArc a.1 a.2.2) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, continuousOn_const, by simp⟩
    | insert a t ha ih =>
      intro hts
      rw [Finset.insert_subset_iff] at hts
      rw [Finset.set_biUnion_insert]
      refine ContinuousLog.HasLogOn.union
        ((isClosed_edgeArc a.1 a.2.2).isCompact.image (continuous_side _ _)).isClosed
        (t.finite_toSet.isClosed_biUnion fun c _ =>
          ((isClosed_edgeArc c.1 c.2.2).isCompact.image (continuous_side _ _)).isClosed)
        ?_ (isLogTrivial_side_edgeArc a.1 a.2.1 a.2.2 φ ?_ ?_) (ih hts.2)
      · convert isPreconnected_empty
        refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
        obtain ⟨⟨z, hz, rfl⟩, hy'⟩ := hy
        obtain ⟨c, hc, w, hw, e⟩ := mem_iUnion₂.1 hy'
        obtain ⟨i, b, j⟩ := a
        obtain ⟨i', b', j'⟩ := c
        obtain ⟨h1, rfl⟩ := side_inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain rfl := eq_of_mem_edgeArc hw hz
        exact ha hc
      · exact hφ.mono (Finset.mem_filter.1 hts.1).2
      · exact fun y hy => hφ0 y ((Finset.mem_filter.1 hts.1).2 hy)
  obtain ⟨θ, hθ, hθe⟩ := key s subset_rfl
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hAc
    (⟨A.domRestrict θ, continuousOn_iff_continuous_domRestrict.1 hθ⟩ : C(A, ℂ))
  let Q := closure (P \ D.face x)
  have hQ : D.face x ∩ Q ⊆ A := by
    rintro y ⟨hy, hyQ⟩
    by_contra hyA
    have hs : ∀ i b z, D.side i b z ≠ y := by
      rintro i b z rfl
      obtain ⟨j, hj⟩ :=
        exists_mem_edgeArc ((D.slab_mem_iff i _).1 (face_subset x hy).1) (hk i b z hy)
      refine hyA (mem_iUnion₂.2 ⟨⟨i, b, j⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        ⟨z, hj, rfl⟩⟩)
      rw [show D.face x = D.face (D.side i b z) from connectedComponentIn_eq hy]
      refine ((isPreconnected_edgeArc i j).image _
        (continuous_side i b).continuousOn).subset_connectedComponentIn ⟨z, hj, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact side_mem b (edgeArc_subset_edges i j hw)
    obtain ⟨U, hU, hyU, hUF⟩ := mem_nhdsWithin.1 (face_mem_nhdsWithin_of_notMem_side hy hs)
    obtain ⟨v, hvU, hvP, hvF⟩ := mem_closure_iff.1 hyQ U hU hyU
    exact hvF (hUF ⟨hvU, hvP⟩)
  refine ⟨(D.face x).piecewise φ fun y => Complex.exp (L y), ?_, fun y _ => ?_,
    piecewise_eqOn _ _ _⟩
  · refine ContinuousOn.mono ?_ (show P ⊆ D.face x ∪ Q from fun y hy => ?_)
    · refine ContinuousOn.union_of_isClosed (hφ.congr (piecewise_eqOn _ _ _))
        ((Complex.continuous_exp.comp L.continuous).continuousOn.congr fun y hy => ?_)
        (isClosed_face hP x) isClosed_closure
      by_cases hyF : y ∈ D.face x
      · have hyA := hQ ⟨hyF, hy⟩
        rw [piecewise_eq_of_mem _ _ _ hyF, hθe y hyA]
        exact congrArg Complex.exp (DFunLike.congr_fun hL ⟨y, hyA⟩).symm
      · rw [piecewise_eq_of_notMem _ _ _ hyF]
        rfl
    · by_cases hyF : y ∈ D.face x
      exacts [Or.inl hyF, Or.inr (subset_closure ⟨hy, hyF⟩)]
  · by_cases hyF : y ∈ D.face x
    · rw [piecewise_eq_of_mem _ _ _ hyF]
      exact hφ0 y hyF
    · rw [piecewise_eq_of_notMem _ _ _ hyF]
      exact Complex.exp_ne_zero _

/-- **A face that meets only sides with edges is a closed disc**, its rim being the boundary of
the face. -/
theorem exists_disc_face (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m)
    {x : X} (hk : ∀ i b z, D.side i b z ∈ D.face x → D.sides i ≠ 0) (hx : x ∈ P ∩ D.cut) :
    ∃ e : closedBall (0 : ℂ) 1 → X, IsEmbedding e ∧ range e = D.face x ∧
      ∀ z (h : e z ∈ D.face x),
        (⟨e z, h⟩ : D.face x) ∈ boundary 2 ↥(D.face x) ↔ ‖(z : ℂ)‖ = 1 := by
  obtain ⟨-, -, -, -, hPc, -, hP2, hinj⟩ := hP
  have := hX.t2Space
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨a⟩ : Nonempty (connectedComponentIn D.cut x ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := D.nonempty_homeomorph_ball x hx.2
  let K := connectedComponentIn D.cut x
  let E := EuclideanSpace ℝ (Fin 3)
  have hFK : D.face x ⊆ K := connectedComponentIn_mono x inter_subset_right
  let ι : sphere (0 : E) 1 → X := fun v => (a.symm ⟨v, sphere_subset_closedBall v.2⟩ : X)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp
    (a.symm.isEmbedding.comp (IsEmbedding.inclusion sphere_subset_closedBall))
  have hFι : D.face x ⊆ range ι := fun y hy => by
    have h1 := norm_eq_one_of_mem_boundary a ⟨y, hFK hy⟩
      (hX.subset_boundary (face_subset x hy).1)
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, by simp [ι]⟩
  let F' : Set (sphere (0 : E) 1) := ι ⁻¹' D.face x
  have himg : ι '' F' = D.face x := image_preimage_eq_of_subset hFι
  let h : F' ≃ₜ D.face x :=
    (IsEmbedding.toHomeomorph (hι.comp IsEmbedding.subtypeVal)).trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]; exact himg))
  have hh : ∀ v : F', (h v : X) = ι v := fun v => rfl
  have hFm := isTopologicalManifold_face x hk hP2
  have hF'm : IsTopologicalManifold 2 F' := hFm.of_homeomorph h.symm
  have hcF : IsConnected (D.face x) := isConnected_connectedComponentIn_iff.2 hx
  have hF'c : IsCompact F' := hι.isCompact_iff.2 (himg ▸ (isClosed_face hPc x).isCompact)
  have hF'conn : IsConnected F' := by
    rw [IsConnected, ← hι.isInducing.isPreconnected_image, himg]
    exact ⟨hcF.nonempty.elim fun y hy => ⟨(h.symm ⟨y, hy⟩).1, (h.symm ⟨y, hy⟩).2⟩, hcF.2⟩
  -- the face is not the whole sphere
  have hne : F' ≠ univ := fun e => by
    have hKP : ∀ y ∈ K, (∃ i c z, D.side i c z = y) → y ∈ P := fun y hy => by
      rintro ⟨i, c, z, rfl⟩
      have h1 := norm_eq_one_of_slab a ⟨_, hy⟩ (rfl : D.side i c z = D.side i c z)
      have : (⟨_, mem_sphere_zero_iff_norm.2 h1⟩ : sphere (0 : E) 1) ∈ F' := e ▸ mem_univ _
      simpa [F', ι] using (face_subset x this).1
    have hKo : IsOpen K := isOpen_iff_mem_nhds.2 fun y hy =>
      mem_interior_iff_mem_nhds.1 <| mem_interior_component hX.isManifold hy fun hs => by
        obtain ⟨i, c, z, rfl⟩ := mem_iUnion₂.1 hs
        have hc : D.side i c ⟨0, by simp⟩ ∈ K := by
          rw [show K = connectedComponentIn D.cut (D.side i c z) from connectedComponentIn_eq hy,
            connectedComponentIn_side_eq i c z ⟨0, by simp⟩]
          exact mem_connectedComponentIn (range_side_subset_cut i c (mem_range_self _))
        simpa using ((D.slab_mem_iff i _).1 (hKP _ hc ⟨i, c, _, rfl⟩)).1
    have hKc : IsClosed K := isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx.2))
        (closure_minimal (connectedComponentIn_subset _ _) isClosed_cut))
    have hu : K = univ := IsClopen.eq_univ ⟨hKc, hKo⟩ ⟨x, mem_connectedComponentIn hx.2⟩
    have := (slab_mem_cut_iff (D := D) ⟨0, hm⟩ (⟨0, by simp⟩, 0)).1
      (connectedComponentIn_subset D.cut x (hu ▸ mem_univ _))
    simp at this
  -- maps to the punctured plane have logarithms
  have := hFm.locallyPathConnectedSpace
  have : ConnectedSpace (D.face x) := isConnected_iff_connectedSpace.1 hcF
  have := hFm.pathConnectedSpace
  have hlogF : ∀ f : C(F', {z : ℂ // z ≠ 0}), ∃ L : C(F', ℂ), ∀ v, Complex.exp (L v) = f v := by
    intro f
    let f' : C(D.face x, {z : ℂ // z ≠ 0}) :=
      f.comp ⟨h.symm, h.symm.continuous⟩
    classical
    let φ : X → ℂ := fun y => if hy : y ∈ D.face x then (f' ⟨y, hy⟩ : ℂ) else 1
    have hφ : ContinuousOn φ (D.face x) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp f'.continuous).congr fun y => ?_
      simp [φ, y.2]
    obtain ⟨g, hg, hg0, hgφ⟩ := exists_extension_face hPc hk hφ
      fun y hy => by simp only [φ, dif_pos hy]; exact (f' ⟨y, hy⟩).2
    let G : C(P, {z : ℂ // z ≠ 0}) :=
      ⟨fun p => ⟨g p, hg0 p p.2⟩, hg.domRestrict.subtype_mk _⟩
    let inc : C(D.face x, P) :=
      ⟨inclusion fun y hy => (face_subset x hy).1, continuous_inclusion _⟩
    have hGf : ∀ y, G (inc y) = f' y := fun y => Subtype.ext <| by
      show g y = _
      rw [hgφ y.2]
      simp [φ, y.2]
    have hnull : ∀ γ : Path (⟨x, mem_connectedComponentIn hx⟩ : D.face x) _,
        (γ.map (G.comp inc).continuous).Homotopic (Path.refl _) := fun γ => by
      have : SimplyConnectedSpace K := by
        have : ContractibleSpace (closedBall (0 : E) 1) :=
          (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
        have : ContractibleSpace K := a.contractibleSpace
        infer_instance
      let incK : C(D.face x, K) := ⟨inclusion hFK, continuous_inclusion _⟩
      have hK : (γ.map incK.continuous).Homotopic (Path.refl _) :=
        SimplyConnectedSpace.paths_homotopic _ _
      have hXn : ((γ.map inc.continuous).map continuous_subtype_val).Homotopic
          (Path.refl _) := hK.map ⟨Subtype.val, continuous_subtype_val⟩
      have hPn : (γ.map inc.continuous).Homotopic (Path.refl _) :=
        Quotient.exact (hinj _ (a₁ := FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (γ.map inc.continuous)))
          (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl _)))
          (Quotient.sound hXn))
      exact hPn.map G
    obtain ⟨L, hL⟩ := exists_log_of_loops_null (G.comp inc) _ hnull
    refine ⟨L.comp ⟨h, h.continuous⟩, fun v => ?_⟩
    show Complex.exp (L (h v)) = _
    rw [hL, ContinuousMap.comp_apply, hGf]
    exact congrArg (fun w => (f w : ℂ)) (h.symm_apply_apply v)
  obtain ⟨e, he, hr, hb⟩ := exists_disc_of_isPreconnected_compl hF'm hF'c hF'conn hne
    (isPreconnected_compl_of_log hF'c hlogF)
  refine ⟨ι ∘ e, hι.comp he, by rw [range_comp, hr, himg], fun z hz => ?_⟩
  have hz' : e z ∈ F' := hz
  rw [← hb z hz', show (⟨(ι ∘ e) z, hz⟩ : D.face x) = h ⟨e z, hz'⟩ from rfl,
    mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding]

end SkeinStructure.Guts.DiscSystem

end
