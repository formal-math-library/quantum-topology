/-
Translates of claspers in `ℝ × ℂ`: the translations as a family of diffeomorphisms, the vertical
lines over a lattice of points of the real axis, and the edge between two disk-leaves and its
translates as tree claspers for these lines.
-/
import Canon.Lemmas.Clasper.Forest
import Canon.Lemmas.Clasper.DiskLeafCrossing
import Canon.Lemmas.Clasper.BoxExample

/-!
# Translates of claspers in `ℝ × ℂ`

## Main definitions and results

* `Clasper.shiftMap v`, `Clasper.shiftDiffeo v t`: the translation of `ℝ × ℂ` by `v`, and the
  translations by the multiples `t • v` as diffeomorphisms depending smoothly on `t`.
* `Clasper.periodicLines`: the vertical lines over the integer multiples of `26/5`; the
  translations by the vectors `Clasper.periodVec a n` preserve them.
* `Clasper.TreeClasper.periodicEdge`, `Clasper.TreeClasper.shift`: the edge between two
  disk-leaves as a simple tree clasper for these lines, and the translates of a tree clasper for
  them.
* `Clasper.GraphClasper.carriedOnto_map`: a smooth injective map carries a graph clasper onto its
  image, piece by piece.
* `Clasper.GraphClasper.disjoint_diskLeaf`: different disk-leaves are disjoint.
* `Clasper.doubleCrossedEdge`: the edge between two disk-leaves for three lines, two of which run
  through one disk-leaf.
* `Clasper.slideMap`, `Clasper.ForestClasper.slidEdges`: the edge at a given height together with
  a translate of the edge at the height `3`, and the map that moves the lower of two such
  components upwards through the other one.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Translations -/

/-- The translation of `ℝ × ℂ` by the vector `v`. -/
def shiftMap (v : ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℂ := p + v

/-- A translation is smooth. -/
theorem contMDiff_shiftMap (v : ℝ × ℂ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (shiftMap v) :=
  (contDiff_id.add contDiff_const).contMDiff

/-- A translation is injective. -/
theorem injective_shiftMap (v : ℝ × ℂ) : Function.Injective (shiftMap v) :=
  add_left_injective v

/-- A translation is a topological embedding. -/
theorem isEmbedding_shiftMap (v : ℝ × ℂ) : Topology.IsEmbedding (shiftMap v) :=
  (Homeomorph.addRight v).isEmbedding

/-- A translation preserves the standard orientation of `ℝ × ℂ`. -/
theorem preserves_shiftMap (v : ℝ × ℂ) : stdOr.Preserves stdOr (shiftMap v) := fun z => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h : shiftMap v = fun p : ℝ × ℂ => p + v := rfl
  rw [h, fderiv_add_const, fderiv_fun_id]
  have : ((ContinuousLinearMap.id ℝ (ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.id := rfl
  rw [ContinuousLinearMap.det, this, LinearMap.det_id]
  exact one_pos

/-- A translation takes its values in the interior of the model space, which has no boundary. -/
theorem shiftMap_mem_interior (v x : ℝ × ℂ) :
    shiftMap v x ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ _

/-- The translations by the multiples `t • v` of a vector `v`: a family of diffeomorphisms of
`ℝ × ℂ`, the identity for `t = 0` and the translation by `v` for `t = 1`. -/
def shiftDiffeo (v : ℝ × ℂ) (t : ℝ) : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) where
  toEquiv := Equiv.addRight (t • v)
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- The member at time `t` of the family of translations is the translation by `t • v`. -/
theorem shiftDiffeo_apply (v : ℝ × ℂ) (t : ℝ) (x : ℝ × ℂ) : shiftDiffeo v t x = x + t • v := rfl

/-- The family of translations depends smoothly on the time and the point together. -/
theorem contMDiff_shiftDiffeo (v : ℝ × ℂ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × (ℝ × ℂ) => shiftDiffeo v p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => p.2 + p.1 • v :=
    contDiff_snd.add (contDiff_fst.smul contDiff_const)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × (ℝ × ℂ) => p.2 + p.1 • v) := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The family of translations starts at the identity. -/
theorem shiftDiffeo_zero (v : ℝ × ℂ) :
    shiftDiffeo v 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞ :=
  Diffeomorph.ext fun x => by rw [shiftDiffeo_apply, zero_smul, add_zero]; rfl

/-- The family of translations ends at the translation by `v`. -/
theorem shiftDiffeo_one (v : ℝ × ℂ) : ⇑(shiftDiffeo v 1) = shiftMap v :=
  funext fun x => by rw [shiftDiffeo_apply, one_smul]; rfl

/-! ### The periodic lines -/

/-- The vertical lines of `ℝ × ℂ` over the integer multiples of `26/5`, the distance between the
centres of the two disk-leaves of the standard edge. -/
def periodicLines : Set (ℝ × ℂ) := {p | ∃ n : ℤ, p.2 = (26 / 5 : ℂ) * n}

/-- The vector with height `a` and with `n` times the period `26/5` along the real axis. -/
def periodVec (a : ℝ) (n : ℤ) : ℝ × ℂ := (a, (26 / 5 : ℂ) * n)

/-- The translations by the vectors `periodVec a n` preserve the periodic lines. -/
theorem shiftMap_mem_periodicLines (a : ℝ) (n : ℤ) (x : ℝ × ℂ) :
    shiftMap (periodVec a n) x ∈ periodicLines ↔ x ∈ periodicLines := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - n, ?_⟩
    have : x.2 + (26 / 5 : ℂ) * n = (26 / 5 : ℂ) * m := hm
    push_cast
    linear_combination this
  · rintro ⟨m, hm⟩
    refine ⟨m + n, ?_⟩
    show x.2 + (26 / 5 : ℂ) * n = _
    rw [hm]
    push_cast
    ring

/-- The vertical translations preserve the periodic lines, at all times. -/
theorem shiftDiffeo_image_periodicLines (a t : ℝ) :
    shiftDiffeo (periodVec a 0) t '' periodicLines = periodicLines := by
  have h : ∀ x : ℝ × ℂ, (x + t • periodVec a 0).2 = x.2 := fun x => by
    show x.2 + t • ((26 / 5 : ℂ) * ((0 : ℤ) : ℂ)) = x.2
    simp
  ext y
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    exact ⟨n, (h x).trans hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨y + (-t) • periodVec a 0, ⟨n, ?_⟩, ?_⟩
    · show y.2 + (-t) • ((26 / 5 : ℂ) * ((0 : ℤ) : ℂ)) = _
      simpa using hn
    · rw [shiftDiffeo_apply, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

/-- The periodic lines form a closed set. -/
theorem isClosed_periodicLines : IsClosed periodicLines := by
  have e : periodicLines =
      {p : ℝ × ℂ | p.2.im = 0 ∧ Real.sin (5 * Real.pi / 26 * p.2.re) = 0} := by
    ext p
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨by rw [hn]; simp, ?_⟩
      rw [Real.sin_eq_zero_iff]
      refine ⟨n, ?_⟩
      have : p.2.re = 26 / 5 * n := by rw [hn]; simp
      rw [this]
      ring
    · rintro ⟨him, hsin⟩
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
      refine ⟨n, Complex.ext ?_ ?_⟩
      · have hpi := Real.pi_pos
        have : p.2.re = 26 / 5 * n := by
          field_simp at hn ⊢
          nlinarith
        rw [this]
        simp
      · rw [him]
        simp
  rw [e]
  exact (isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const).inter
    (isClosed_eq (Real.continuous_sin.comp
      (continuous_const.mul (Complex.continuous_re.comp continuous_snd))) continuous_const)

/-- The periodic lines meet the domain of the chart of a disk-leaf in the vertical segment over
the centre. -/
theorem mem_periodicLines_iff_of_mem_diskLeafDomain (p : ℝ × ℂ) (hp : p ∈ diskLeafDomain) :
    p ∈ periodicLines ↔ p.2 = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have hre : |p.2.re| < 7 / 2 := by
      rcases hp with ⟨-, h⟩ | ⟨-, h0, h1, -⟩
      · exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (h.trans (by norm_num))
      · rw [abs_lt]
        constructor <;> linarith
    have hre' : p.2.re = 26 / 5 * n := by
      rw [hn]
      simp
    have hn0 : n = 0 := by
      rw [hre', abs_lt] at hre
      have h1 : (n : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < n := by linarith
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    rw [hn, hn0]
    simp
  · intro h
    exact ⟨0, by rw [h]; simp⟩

/-- The periodic lines meet the image of the domain of the chart of a disk-leaf under the half
turn of the band in the vertical segment over the centre. -/
theorem stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain (p : ℝ × ℂ)
    (hp : p ∈ diskLeafDomain) : stdFlip false p ∈ periodicLines ↔ p.2 = 0 := by
  rw [← mem_periodicLines_iff_of_mem_diskLeafDomain p hp, stdFlip_false]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨1 - n, ?_⟩
    have : (26 / 5 : ℂ) - p.2 = (26 / 5 : ℂ) * n := hn
    push_cast
    linear_combination -this
  · rintro ⟨n, hn⟩
    refine ⟨1 - n, ?_⟩
    show (26 / 5 : ℂ) - p.2 = _
    rw [hn]
    push_cast
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-! ### Disk-leaves and images of graph claspers -/

namespace GraphClasper

/-- Different disk-leaves of a graph clasper are disjoint. -/
theorem disjoint_diskLeaf (G : GraphClasper o γ) {d d' : Fin G.numDiskLeaves} (hne : d ≠ d') :
    Disjoint (G.diskLeaf d) (G.diskLeaf d') := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.2.1 d, h.2.2.2.1 d', Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
  rcases (h.2.2.2.2.2.2.1 (Sum.inr (Sum.inl d')) (Sum.inr (Sum.inl d)) p' p
    (stdDisc_subset_diskLeafDomain hp') (stdDisc_subset_diskLeafDomain hp)).1 hpp' with
    ⟨e, -⟩ | ⟨x, y, -, -, -, -, q, -, rfl, rfl⟩
  · exact hne (Sum.inl.inj (Sum.inr.inj e)).symm
  · have h1 := hp'.2.2 (endSlot x)
    have h2 := hp.2.2 (endSlot y)
    simp only [slotRot, conj_slotDir_mul_cancel] at h1 h2
    have h3 : (stdFlip (twist (ends x).1) q).2.re = 26 / 5 - q.2.re := by
      cases twist (ends x).1 <;> simp [stdFlip]
    linarith

/-- A smooth injective map which preserves orientation carries a graph clasper onto its image,
respecting the decompositions: the images of the leaves, of the disk-leaves, of the nodes and of
the edges are those of the image, and neither clasper has a box. -/
theorem carriedOnto_map (G : GraphClasper o γ) {j : M → M} (hj : ContMDiff I I ∞ j)
    (hinj : Function.Injective j) (hor : o.Preserves o j) (hint : ∀ x, j x ∈ I.interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ) :
    Set.image j '' Set.range G.toBoxedClasper.leaf =
        Set.range (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.leaf ∧
      Set.image j '' Set.range G.toBoxedClasper.diskLeaf =
        Set.range (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.diskLeaf ∧
      Set.image j '' (G.toBoxedClasper.node '' G.toBoxedClasper.boxesᶜ) =
        (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.node ''
          (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.boxesᶜ ∧
      Set.image j '' Set.range G.toBoxedClasper.edge =
        Set.range (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.edge ∧
      Prod.map (Set.image j) (Set.image j) '' Set.range (fun v : G.toBoxedClasper.boxes =>
          (G.toBoxedClasper.node v, G.toBoxedClasper.outputEnd v)) =
        Set.range fun v : (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.boxes =>
          ((G.map o γ j hj hinj hor hint hγ).toBoxedClasper.node v,
            (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.outputEnd v) := by
  refine ⟨(Set.range_comp (Set.image j) G.leaf).symm,
    (Set.range_comp (Set.image j) G.diskLeaf).symm, ?_,
    (Set.range_comp (Set.image j) G.edge).symm, ?_⟩
  · show Set.image j '' (G.node '' (∅ : Set (Fin G.numNodes))ᶜ) =
      (fun v => j '' G.node v) '' (∅ : Set (Fin G.numNodes))ᶜ
    rw [Set.image_image]
  · have h1 : IsEmpty G.toBoxedClasper.boxes := ⟨fun v => v.2⟩
    have h2 : IsEmpty (G.map o γ j hj hinj hor hint hγ).toBoxedClasper.boxes := ⟨fun v => v.2⟩
    rw [Set.range_eq_empty, Set.range_eq_empty, Set.image_empty]

end GraphClasper

/-! ### The edge between two disk-leaves and its translates -/

namespace TreeClasper

/-- The edge between two disk-leaves, as a tree clasper for the periodic lines: the lines over
`0` and over `26/5` run through the centres of its two disk-leaves. -/
def periodicEdge : TreeClasper stdOr periodicLines :=
  ⟨edgeTree periodicLines (exChart_mem_iff_of_segments
    mem_periodicLines_iff_of_mem_diskLeafDomain
    stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain), isTree_edgeTree _ _⟩

/-- The edge between two disk-leaves is a simple tree clasper for the periodic lines. -/
theorem isSimple_periodicEdge : periodicEdge.IsSimple :=
  ⟨⟨Nat.two_pos, rfl⟩, isSimple_edgeTree mem_periodicLines_iff_of_mem_diskLeafDomain
    stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain⟩

/-- The surface of the edge between two disk-leaves lies at height `0`, over points of the plane
with real part at least `-29/10`. -/
theorem periodicEdge_carrier_subset {p : ℝ × ℂ} (hp : p ∈ periodicEdge.carrier) :
    p.1 = 0 ∧ -(29 / 10) ≤ p.2.re := by
  have hc : periodicEdge.carrier = stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand :=
    edgeTree_carrier periodicLines (exChart_mem_iff_of_segments
      mem_periodicLines_iff_of_mem_diskLeafDomain
      stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain)
  rw [hc] at hp
  have hD : ∀ q ∈ stdDisc, q.1 = 0 ∧ |q.2.re| ≤ 29 / 10 := fun q hq =>
    ⟨hq.1, (Complex.abs_re_le_norm _).trans hq.2.1⟩
  rcases hp with (hp | ⟨q, hq, rfl⟩) | hp
  · exact ⟨(hD p hp).1, (abs_le.1 (hD p hp).2).1⟩
  · rw [stdFlip_false]
    refine ⟨(hD q hq).1, ?_⟩
    have h1 := (abs_le.1 (hD q hq).2).2
    have h2 : ((26 / 5 : ℂ) - q.2).re = 26 / 5 - q.2.re := by
      rw [Complex.sub_re]
      norm_num
    show -(29 / 10) ≤ ((26 / 5 : ℂ) - q.2).re
    rw [h2]
    linarith
  · exact ⟨hp.1, by linarith [hp.2.1]⟩

/-- The origin, the centre of the first disk-leaf, lies on the edge between two disk-leaves. -/
theorem zero_mem_carrier_periodicEdge : ((0 : ℝ), (0 : ℂ)) ∈ periodicEdge.carrier := by
  have hD : periodicEdge.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
  exact periodicEdge.toGraphClasper.diskLeaf_subset_carrier (0 : Fin 2) (hD ▸ zero_mem_stdDisc)

/-- The translate of a tree clasper for the periodic lines by the vector `periodVec a n`. -/
def shift (T : TreeClasper stdOr periodicLines) (a : ℝ) (n : ℤ) :
    TreeClasper stdOr periodicLines where
  toGraphClasper := T.toGraphClasper.map stdOr periodicLines (shiftMap (periodVec a n))
    (contMDiff_shiftMap _) (injective_shiftMap _) (preserves_shiftMap _) (shiftMap_mem_interior _)
    (shiftMap_mem_periodicLines a n)
  isTree := GraphClasper.IsTree.map (contMDiff_shiftMap _) (injective_shiftMap _)
    (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a n) T.isTree
    (isEmbedding_shiftMap _)

variable (T : TreeClasper stdOr periodicLines) (a : ℝ) (n : ℤ)

/-- The disk-leaves of a translate are the translates of the disk-leaves. -/
theorem diskLeaf_shift (d : Fin T.numDiskLeaves) :
    (T.shift a n).diskLeaf d = shiftMap (periodVec a n) '' T.diskLeaf d := rfl

/-- The surface of a translate is the translate of the surface. -/
theorem carrier_shift : (T.shift a n).carrier = shiftMap (periodVec a n) '' T.carrier :=
  GraphClasper.carrier_map T.toGraphClasper (contMDiff_shiftMap _) (injective_shiftMap _)
    (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a n)

/-- A disk-leaf of a translate meets the periodic lines in the translates of the points in which
the disk-leaf meets them. -/
theorem diskLeaf_shift_inter (d : Fin T.numDiskLeaves) :
    (T.shift a n).diskLeaf d ∩ periodicLines =
      shiftMap (periodVec a n) '' (T.diskLeaf d ∩ periodicLines) := by
  rw [T.diskLeaf_shift a n d]
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    exact ⟨q, ⟨hq, (shiftMap_mem_periodicLines a n q).1 hp⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (shiftMap_mem_periodicLines a n q).2 hq'⟩

/-- A translate of a simple tree clasper is a simple tree clasper. -/
theorem IsSimple.shift {T : TreeClasper stdOr periodicLines} (h : T.IsSimple) (a : ℝ) (n : ℤ) :
    (T.shift a n).IsSimple := by
  refine ⟨h.1, fun d => ?_⟩
  obtain ⟨x, hx⟩ := h.2 d
  exact ⟨shiftMap (periodVec a n) x, by rw [T.diskLeaf_shift_inter a n d, hx, image_singleton]⟩

/-- A tree clasper between the heights `-1` and `1`, with a neighbourhood that an atlas covers,
is apart from the translate of another such tree clasper by a vector of height at least `2` in
absolute value. -/
theorem apart_shift {T₁ T₂ : TreeClasper stdOr periodicLines} {N₁ N₂ : Set (ℝ × ℂ)}
    {κ₁ : Fin T₁.numEdges × Bool → ℝ × ℂ → ℝ × ℂ} {κ₂ : Fin T₂.numEdges × Bool → ℝ × ℂ → ℝ × ℂ}
    (h₁ : T₁.IsSurgeryTube N₁ κ₁) (h₂ : T₂.IsSurgeryTube N₂ κ₂) (hN₁ : ∀ p ∈ N₁, |p.1| < 1)
    (hN₂ : ∀ p ∈ N₂, |p.1| < 1) {a : ℝ} (n : ℤ) (ha : 2 ≤ |a|) :
    T₁.toGraphClasper.Apart (T₂.shift a n).toGraphClasper := by
  refine ⟨N₁, κ₁, shiftMap (periodVec a n) '' N₂, fun x => shiftMap (periodVec a n) ∘ κ₂ x, h₁,
    GraphClasper.IsSurgeryTube.map (contMDiff_shiftMap _) (injective_shiftMap _)
      (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a n) h₂,
    disjoint_left.2 ?_⟩
  rintro p hp ⟨q, hq, rfl⟩
  have h1 := abs_lt.1 (hN₁ _ hp)
  have h2 := abs_lt.1 (hN₂ q hq)
  have h3 : (shiftMap (periodVec a n) q).1 = q.1 + a := rfl
  rcases le_abs.1 ha with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The translates of two tree claspers between the heights `-1` and `1`, with neighbourhoods
that atlases cover, by vectors whose heights differ by at least `2`, are apart. -/
theorem apart_shift_shift {T₁ T₂ : TreeClasper stdOr periodicLines} {N₁ N₂ : Set (ℝ × ℂ)}
    {κ₁ : Fin T₁.numEdges × Bool → ℝ × ℂ → ℝ × ℂ} {κ₂ : Fin T₂.numEdges × Bool → ℝ × ℂ → ℝ × ℂ}
    (h₁ : T₁.IsSurgeryTube N₁ κ₁) (h₂ : T₂.IsSurgeryTube N₂ κ₂) (hN₁ : ∀ p ∈ N₁, |p.1| < 1)
    (hN₂ : ∀ p ∈ N₂, |p.1| < 1) {a₁ a₂ : ℝ} (n₁ n₂ : ℤ) (ha : 2 ≤ |a₁ - a₂|) :
    (T₁.shift a₁ n₁).toGraphClasper.Apart (T₂.shift a₂ n₂).toGraphClasper := by
  refine ⟨shiftMap (periodVec a₁ n₁) '' N₁, fun x => shiftMap (periodVec a₁ n₁) ∘ κ₁ x,
    shiftMap (periodVec a₂ n₂) '' N₂, fun x => shiftMap (periodVec a₂ n₂) ∘ κ₂ x,
    GraphClasper.IsSurgeryTube.map (contMDiff_shiftMap _) (injective_shiftMap _)
      (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a₁ n₁) h₁,
    GraphClasper.IsSurgeryTube.map (contMDiff_shiftMap _) (injective_shiftMap _)
      (preserves_shiftMap _) (shiftMap_mem_interior _) (shiftMap_mem_periodicLines a₂ n₂) h₂,
    disjoint_left.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
  have h1 := abs_lt.1 (hN₁ _ hp)
  have h2 := abs_lt.1 (hN₂ q hq)
  have h3 : q.1 + a₂ = p.1 + a₁ := congrArg Prod.fst hpq
  rcases le_abs.1 ha with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The neighbourhood of the edge between two disk-leaves for the periodic lines which its atlas
covers, with the tubes of its framed link. -/
theorem isSurgeryTube_periodicEdge :
    periodicEdge.IsSurgeryTube (diskLeafDomain ∪ stdFlip false '' diskLeafDomain)
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) :=
  isSurgeryTube_edgeTree periodicLines (exChart_mem_iff_of_segments
    mem_periodicLines_iff_of_mem_diskLeafDomain
    stdFlip_mem_periodicLines_iff_of_mem_diskLeafDomain)

end TreeClasper

/-! ### An edge crossed twice -/

/-- The points `0` and `1/4` of the plane are at distance less than `1/2` from the origin. -/
theorem norm_lt_half_of_mem_pair : ∀ ζ ∈ ({0, 1 / 4} : Finset ℂ), ‖ζ‖ < 1 / 2 := by
  intro ζ hζ
  rcases Finset.mem_insert.1 hζ with rfl | h
  · norm_num
  · rw [Finset.mem_singleton.1 h]
    norm_num

/-- The origin of the plane is at distance less than `1/2` from the origin. -/
theorem norm_lt_half_of_mem_singleton : ∀ ζ ∈ ({0} : Finset ℂ), ‖ζ‖ < 1 / 2 := by
  intro ζ hζ
  rw [Finset.mem_singleton.1 hζ]
  norm_num

/-- The edge between two disk-leaves, as a graph clasper for three vertical lines: the lines
over `0` and over `1/4` run through the first disk-leaf, the line over `26/5` through the
second. -/
def doubleCrossedEdge : GraphClasper stdOr (edgeLines {0, 1 / 4} {0}) :=
  edgeTree _ (exChart_mem_edgeLines norm_lt_half_of_mem_pair norm_lt_half_of_mem_singleton)

/-- The edge with a disk-leaf crossed by two lines is not simple. -/
theorem not_isSimple_doubleCrossedEdge : ¬ doubleCrossedEdge.IsSimple := by
  rw [doubleCrossedEdge, isSimple_edgeTree_edgeLines_iff norm_lt_half_of_mem_pair
    norm_lt_half_of_mem_singleton]
  rintro ⟨h, -⟩
  rw [Finset.card_pair (by norm_num)] at h
  exact absurd h (by decide)

/-- Every disk-leaf of the edge crossed twice meets the lines. -/
theorem doubleCrossedEdge_inter_nonempty (d : Fin 2) :
    (doubleCrossedEdge.diskLeaf d ∩ edgeLines {0, 1 / 4} {0}).Nonempty := by
  fin_cases d
  · have h := edgeTree_edgeLines_diskLeaf_zero_inter norm_lt_half_of_mem_pair
      norm_lt_half_of_mem_singleton
    exact ⟨(0, 0), by
      show _ ∈ (edgeTree (edgeLines {0, 1 / 4} {0}) _).diskLeaf (0 : Fin 2) ∩ _
      rw [h]
      exact ⟨0, by simp, rfl⟩⟩
  · have h := edgeTree_edgeLines_diskLeaf_one_inter norm_lt_half_of_mem_pair
      norm_lt_half_of_mem_singleton
    exact ⟨(0, 26 / 5 - 0), by
      show _ ∈ (edgeTree (edgeLines {0, 1 / 4} {0}) _).diskLeaf (1 : Fin 2) ∩ _
      rw [h]
      exact ⟨0, by simp, rfl⟩⟩

/-! ### Sliding an edge through a translate of itself -/

/-- A map that is given by one smooth map below the level `c` of a continuous function and by
another smooth map elsewhere is smooth at the points off the level `c`. -/
theorem contMDiffAt_ite_lt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {h : N → ℝ} (hh : Continuous h) {F G : N → M}
    (hF : ContMDiff J I ∞ F) (hG : ContMDiff J I ∞ G) {c : ℝ} {p : N} (hp : h p ≠ c) :
    ContMDiffAt J I ∞ (fun q => if h q < c then F q else G q) p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · refine hF.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hh continuous_const).mem_nhds hlt] with q hq
    exact if_pos hq
  · refine hG.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds hgt] with q hq
    exact if_neg (not_lt.2 (le_of_lt hq))

/-- The map that at time `t` translates the points of height less than `3/2` by `6 t` upwards
and leaves the other points where they are. -/
def slideMap (t : ℝ) (x : ℝ × ℂ) : ℝ × ℂ :=
  if x.1 < 3 / 2 then shiftDiffeo (periodVec 6 0) t x else x

/-- The sliding map is smooth in the time and the point together, off the height `3/2`. -/
theorem contMDiffAt_slideMap {p : ℝ × (ℝ × ℂ)} (hp : p.2.1 ≠ 3 / 2) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × (ℝ × ℂ) => slideMap p.1 p.2) p :=
  contMDiffAt_ite_lt (h := fun p : ℝ × (ℝ × ℂ) => p.2.1) (continuous_fst.comp continuous_snd)
    (contMDiff_shiftDiffeo _) contMDiff_snd hp

/-- The map that translates the points of height more than `9/2` by `6` downwards and leaves
the other points where they are. -/
def slideBack (x : ℝ × ℂ) : ℝ × ℂ :=
  if x.1 < 9 / 2 then x else shiftMap (-(periodVec 6 0)) x

/-- The map that undoes the sliding is smooth off the height `9/2`. -/
theorem contMDiffAt_slideBack {x : ℝ × ℂ} (hx : x.1 ≠ 9 / 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ slideBack x :=
  contMDiffAt_ite_lt (h := fun x : ℝ × ℂ => x.1) continuous_fst contMDiff_id
    (contMDiff_shiftMap _) hx

namespace TreeClasper

/-- The points of the surface of a translate of the edge have the height of the translation. -/
theorem fst_eq_of_mem_carrier_shift {a : ℝ} {n : ℤ} {x : ℝ × ℂ}
    (hx : x ∈ (periodicEdge.shift a n).carrier) : x.1 = a := by
  rw [carrier_shift] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  show z.1 + a = a
  rw [(periodicEdge_carrier_subset hz).1, zero_add]

end TreeClasper

/-- The sliding map at time `t` translates a set at height `0`, moved to the height `0` of the
first edge, by `6 t` upwards. -/
theorem slideMap_image_shift (t : ℝ) {Q : Set (ℝ × ℂ)} (hQ : ∀ x ∈ Q, x.1 = 0) :
    slideMap t '' (shiftMap (periodVec 0 0) '' Q) = shiftMap (periodVec (6 * t) 0) '' Q := by
  rw [Set.image_image]
  refine Set.image_congr fun x hx => ?_
  have h1 : (shiftMap (periodVec 0 0) x).1 < 3 / 2 := by
    show x.1 + 0 < 3 / 2
    rw [hQ x hx]
    norm_num
  show (if (shiftMap (periodVec 0 0) x).1 < 3 / 2 then
    shiftDiffeo (periodVec 6 0) t (shiftMap (periodVec 0 0) x) else _) = _
  rw [if_pos h1, shiftDiffeo_apply]
  refine Prod.ext ?_ ?_
  · show x.1 + 0 + t * 6 = x.1 + 6 * t
    ring
  · show x.2 + (26 / 5 : ℂ) * ((0 : ℤ) : ℂ) + t • ((26 / 5 : ℂ) * ((0 : ℤ) : ℂ)) =
      x.2 + (26 / 5 : ℂ) * ((0 : ℤ) : ℂ)
    simp

/-- The sliding map leaves the sets at height at least `3/2` where they are. -/
theorem slideMap_image_of_le (t : ℝ) {P : Set (ℝ × ℂ)} (hP : ∀ x ∈ P, 3 / 2 ≤ x.1) :
    slideMap t '' P = P := by
  conv_rhs => rw [← Set.image_id P]
  exact Set.image_congr fun x hx => if_neg (not_lt.2 (hP x hx))

namespace ForestClasper

open TreeClasper

/-- The edge between two disk-leaves at the height `a`, together with its translate at the
height `3` by one period to the side: a forest clasper with two components for the periodic
lines, if the heights differ by at least `2`.  The second disk-leaf of the first component and
the first disk-leaf of the second component are crossed by the same line. -/
def slidEdges (a : ℝ) (ha : 2 ≤ |a - 3|) : ForestClasper stdOr periodicLines :=
  pair (periodicEdge.shift a 0) (periodicEdge.shift 3 1)
    (apart_shift_shift isSurgeryTube_periodicEdge isSurgeryTube_periodicEdge
      (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd)
      0 1 ha)

/-- The surface of the two edges is the union of the surfaces of the two. -/
theorem carrier_slidEdges (a : ℝ) (ha : 2 ≤ |a - 3|) :
    (slidEdges a ha).carrier =
      (periodicEdge.shift a 0).carrier ∪ (periodicEdge.shift 3 1).carrier :=
  GraphClasper.carrier_sum (apart_shift_shift isSurgeryTube_periodicEdge
    isSurgeryTube_periodicEdge (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd)
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) 0 1 ha)

/-- The edge at the height `a` together with the translate of the edge at the height `3` is a
simple strict forest clasper of degree `1` for the periodic lines. -/
theorem slidEdges_mem_simpleOfDegree (a : ℝ) (ha : 2 ≤ |a - 3|) :
    slidEdges a ha ∈ simpleOfDegree stdOr periodicLines 1 :=
  ⟨(forall_tree_pair _ _ _ _).2 ⟨isSimple_periodicEdge.shift a 0, isSimple_periodicEdge.shift 3 1⟩,
    (forall_tree_pair _ _ _ fun T => T.degree = 1).2 ⟨rfl, rfl⟩⟩

end ForestClasper

namespace ForestClasper

/-- The edge between two disk-leaves with, above it at the height `3`, its translate by one
period to the side. -/
def edgeBelowEdge : ForestClasper stdOr periodicLines :=
  slidEdges 0 (by norm_num)

/-- The edge between two disk-leaves at the height `6` with, below it at the height `3`, its
translate by one period to the side. -/
def edgeAboveEdge : ForestClasper stdOr periodicLines :=
  slidEdges 6 (by norm_num)

/-- The centre of the first disk-leaf of the lower edge lies on the edge below its translate. -/
theorem shiftMap_zero_mem_carrier_edgeBelowEdge :
    shiftMap (periodVec 0 0) ((0 : ℝ), (0 : ℂ)) ∈ edgeBelowEdge.carrier := by
  rw [edgeBelowEdge, carrier_slidEdges, TreeClasper.carrier_shift]
  exact Or.inl (mem_image_of_mem _ TreeClasper.zero_mem_carrier_periodicEdge)

/-- The edge below its translate and the edge above it have different surfaces: the first has a
point at the height `0`, and the second has none. -/
theorem carrier_edgeBelowEdge_ne : edgeBelowEdge.carrier ≠ edgeAboveEdge.carrier := by
  intro h
  have h00 := shiftMap_zero_mem_carrier_edgeBelowEdge
  rw [h, edgeAboveEdge, carrier_slidEdges] at h00
  have h0 : (shiftMap (periodVec 0 0) ((0 : ℝ), (0 : ℂ))).1 = 0 := add_zero 0
  rcases h00 with h1 | h1 <;> have h2 := TreeClasper.fst_eq_of_mem_carrier_shift h1 <;>
    rw [h0] at h2 <;> norm_num at h2

/-- The edge below its translate and the edge above it are different forest claspers. -/
theorem edgeBelowEdge_ne_edgeAboveEdge : edgeBelowEdge ≠ edgeAboveEdge := fun h =>
  carrier_edgeBelowEdge_ne (h ▸ rfl)

end ForestClasper

end Clasper
