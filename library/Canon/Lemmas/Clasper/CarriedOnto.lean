/-
Maps that respect the decompositions of claspers, and isotopy of claspers with respect to a link
as an equivalence relation.
-/
import Canon.Clasper.RelativeHomotopy
import Canon.Lemmas.Clasper.CrossesOnce
import Canon.Lemmas.Clasper.PieceComponents

/-!
# Maps that respect the decompositions of claspers

## Main results

* `Clasper.BoxedClasper.isCarriedOnto_id`, `Clasper.BoxedClasper.IsCarriedOnto.comp`,
  `Clasper.BoxedClasper.IsCarriedOnto.symm`: the identity carries a clasper onto itself, a
  composite of maps that carry claspers onto claspers does so, and so does a map that undoes
  such a map on the surface.
* `Clasper.BoxedClasper.IsCarriedOnto.image_carrier`: a map that carries a clasper onto another
  one maps the surface onto the surface.
* `Clasper.BoxedClasper.IsHomotopicRel.carrier_eq_empty_iff`: of two claspers that are homotopic
  with respect to a set, either both have an empty surface or none has.
* `Clasper.BoxedClasper.IsHomotopicRel.isSimple_left`: a clasper that is homotopic with respect
  to a set to some clasper is simple.
* `Clasper.BoxedClasper.IsIsotopicRel.refl`, `Clasper.BoxedClasper.IsIsotopicRel.symm`,
  `Clasper.BoxedClasper.IsIsotopicRel.trans`: isotopy of claspers with respect to a set is an
  equivalence relation.
-/

namespace Clasper

open Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace BoxedClasper

/-! ### Maps that respect the decompositions -/

/-- The identity carries a clasper onto itself. -/
theorem isCarriedOnto_id (G : BoxedClasper o γ) : G.IsCarriedOnto G id := by
  unfold IsCarriedOnto
  rw [Set.image_id_eq, Prod.map_id]
  simp only [Set.image_id]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- If `f` carries `G` onto `G'` and `g` carries `G'` onto `G''`, then `g ∘ f` carries `G` onto
`G''`. -/
theorem IsCarriedOnto.comp {G G' G'' : BoxedClasper o γ} {f g : M → M}
    (h : G.IsCarriedOnto G' f) (h' : G'.IsCarriedOnto G'' g) : G.IsCarriedOnto G'' (g ∘ f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  unfold IsCarriedOnto
  rw [Set.image_comp_eq, ← Prod.map_comp_map]
  simp only [Set.image_comp]
  rw [h1, h2, h3, h4, h5]
  exact ⟨h1', h2', h3', h4', h5'⟩

/-- The output end of a box lies in the surface of the clasper. -/
theorem outputEnd_subset_carrier (G : BoxedClasper o γ) (v : G.boxes) :
    G.outputEnd v ⊆ G.carrier := by
  obtain ⟨e, x, -, hA⟩ := G.outputEnd_mem v
  rw [hA]
  exact (connectedComponentIn_subset _ _).trans
    (inter_subset_left.trans (G.toGraphClasper.edge_subset_carrier e))

/-- Whether a map carries a clasper onto another one depends only on its values on the surface
of the clasper. -/
theorem IsCarriedOnto.congr {G G' : BoxedClasper o γ} {f g : M → M} (h : G.IsCarriedOnto G' f)
    (hfg : ∀ x ∈ G.carrier, f x = g x) : G.IsCarriedOnto G' g := by
  have key : ∀ A : Set M, A ⊆ G.carrier → g '' A = f '' A := fun A hA =>
    Set.image_congr fun x hx => (hfg x (hA hx)).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]
    refine Set.image_congr ?_
    rintro _ ⟨l, rfl⟩
    exact key _ (G.toGraphClasper.leaf_subset_carrier l)
  · rw [← h2]
    refine Set.image_congr ?_
    rintro _ ⟨d, rfl⟩
    exact key _ (G.toGraphClasper.diskLeaf_subset_carrier d)
  · rw [← h3]
    refine Set.image_congr ?_
    rintro _ ⟨v, -, rfl⟩
    exact key _ (G.toGraphClasper.node_subset_carrier v)
  · rw [← h4]
    refine Set.image_congr ?_
    rintro _ ⟨e, rfl⟩
    exact key _ (G.toGraphClasper.edge_subset_carrier e)
  · rw [← h5]
    refine Set.image_congr ?_
    rintro _ ⟨v, rfl⟩
    exact Prod.ext (key _ (G.toGraphClasper.node_subset_carrier v))
      (key _ (G.outputEnd_subset_carrier v))

/-- A map that is undone on the surface of `G` by a map `g` and carries `G` onto `G'` is
undone by `g` piece by piece, so that `g` carries `G'` onto `G`. -/
theorem IsCarriedOnto.symm {G G' : BoxedClasper o γ} {f g : M → M} (h : G.IsCarriedOnto G' f)
    (hg : ∀ x ∈ G.carrier, g (f x) = x) : G'.IsCarriedOnto G g := by
  have key : ∀ A : Set M, A ⊆ G.carrier → g '' (f '' A) = A := fun A hA => by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id A]
    exact Set.image_congr fun x hx => hg x (hA hx)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1, Set.image_image]
    conv_rhs => rw [← Set.image_id (Set.range G.leaf)]
    refine Set.image_congr ?_
    rintro _ ⟨l, rfl⟩
    exact key _ (G.toGraphClasper.leaf_subset_carrier l)
  · rw [← h2, Set.image_image]
    conv_rhs => rw [← Set.image_id (Set.range G.diskLeaf)]
    refine Set.image_congr ?_
    rintro _ ⟨d, rfl⟩
    exact key _ (G.toGraphClasper.diskLeaf_subset_carrier d)
  · rw [← h3, Set.image_image]
    conv_rhs => rw [← Set.image_id (G.node '' G.boxesᶜ)]
    refine Set.image_congr ?_
    rintro _ ⟨v, -, rfl⟩
    exact key _ (G.toGraphClasper.node_subset_carrier v)
  · rw [← h4, Set.image_image]
    conv_rhs => rw [← Set.image_id (Set.range G.edge)]
    refine Set.image_congr ?_
    rintro _ ⟨e, rfl⟩
    exact key _ (G.toGraphClasper.edge_subset_carrier e)
  · rw [← h5, Set.image_image]
    conv_rhs => rw [← Set.image_id (Set.range fun v : G.boxes => (G.node v, G.outputEnd v))]
    refine Set.image_congr ?_
    rintro _ ⟨v, rfl⟩
    exact Prod.ext (key _ (G.toGraphClasper.node_subset_carrier v))
      (key _ (G.outputEnd_subset_carrier v))

/-- A map that carries `G` onto `G'` maps every disk-leaf of `G` onto a disk-leaf of `G'`. -/
theorem IsCarriedOnto.exists_diskLeaf_eq {G G' : BoxedClasper o γ} {f : M → M}
    (h : G.IsCarriedOnto G' f) (d : Fin G.numDiskLeaves) :
    ∃ d', f '' G.diskLeaf d = G'.diskLeaf d' := by
  have : f '' G.diskLeaf d ∈ Set.range G'.diskLeaf := by
    rw [← h.2.1]
    exact ⟨_, ⟨d, rfl⟩, rfl⟩
  obtain ⟨d', hd'⟩ := this
  exact ⟨d', hd'.symm⟩

/-- A map that carries `G` onto `G'` maps some disk-leaf of `G` onto any given disk-leaf of
`G'`. -/
theorem IsCarriedOnto.exists_image_eq_diskLeaf {G G' : BoxedClasper o γ} {f : M → M}
    (h : G.IsCarriedOnto G' f) (d' : Fin G'.numDiskLeaves) :
    ∃ d, f '' G.diskLeaf d = G'.diskLeaf d' := by
  have : G'.diskLeaf d' ∈ Set.image f '' Set.range G.diskLeaf := by
    rw [h.2.1]
    exact ⟨d', rfl⟩
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := this
  exact ⟨d, hd⟩

/-- A map that carries `G` onto `G'` maps the surface of `G` onto the surface of `G'`. -/
theorem IsCarriedOnto.image_carrier {G G' : BoxedClasper o γ} {f : M → M}
    (h : G.IsCarriedOnto G' f) : f '' G.carrier = G'.carrier := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hn : Set.image f '' Set.range G.node = Set.range G'.node := by
    have e : ∀ G : BoxedClasper o γ, Set.range G.node = G.node '' G.boxesᶜ ∪
        Prod.fst '' Set.range fun v : G.boxes => (G.node v, G.outputEnd v) := by
      intro G
      ext A
      constructor
      · rintro ⟨v, rfl⟩
        by_cases hv : v ∈ G.boxes
        · exact Or.inr ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
      · rintro (⟨v, -, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
        · exact ⟨v, rfl⟩
        · exact ⟨v, rfl⟩
    rw [e G, e G', Set.image_union, h3, ← h5]
    congr 1
    rw [Set.image_image, Set.image_image]
    rfl
  have hU : ∀ {n : ℕ} (p : Fin n → Set M), f '' ⋃ i, p i = ⋃₀ (Set.image f '' Set.range p) := by
    intro n p
    rw [Set.image_iUnion, ← Set.sUnion_range, ← Set.range_comp]
    rfl
  unfold GraphClasper.carrier
  rw [Set.image_union, Set.image_union, Set.image_union, hU, hU, hU, hU, h1, h2, hn, h4,
    Set.sUnion_range, Set.sUnion_range, Set.sUnion_range, Set.sUnion_range]

/-- A map `ψ` that undoes on the surface of `G` a map `φ` which carries `G` onto `G'` takes the
surface of `G'` into that of `G`, and `φ` undoes it there. -/
theorem IsCarriedOnto.apply_mem_carrier {G G' : BoxedClasper o γ} {φ ψ : M → M}
    (hc : G.IsCarriedOnto G' φ) (hψφ : ∀ x ∈ G.carrier, ψ (φ x) = x) {x : M}
    (hx : x ∈ G'.carrier) : ψ x ∈ G.carrier ∧ φ (ψ x) = x := by
  rw [← hc.image_carrier] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hψφ y hy]
  exact ⟨hy, rfl⟩

/-- Of two claspers that are homotopic with respect to `γ`, the surface of one is empty exactly
when the surface of the other is. -/
theorem IsHomotopicRel.carrier_eq_empty_iff {G G' : BoxedClasper o γ} (h : G.IsHomotopicRel G') :
    G.carrier = ∅ ↔ G'.carrier = ∅ := by
  obtain ⟨f, -, -, ⟨hc, -⟩, -⟩ := h
  rw [← hc.image_carrier, Set.image_eq_empty]

/-- A clasper that is homotopic with respect to `γ` to some clasper is simple: each of its
disk-leaves meets `γ` in exactly one point. -/
theorem IsHomotopicRel.isSimple_left {G G' : BoxedClasper o γ} (h : G.IsHomotopicRel G') :
    G.toGraphClasper.IsSimple := by
  obtain ⟨f, -, h0, -, h3, -⟩ := h
  intro d
  obtain ⟨x, hx, hD⟩ := h3 0 ⟨le_refl _, zero_le_one⟩ d
  have e : f 0 '' G.diskLeaf d = G.diskLeaf d := by
    conv_rhs => rw [← Set.image_id (G.diskLeaf d)]
    exact Set.image_congr fun y hy => h0 y (G.toGraphClasper.diskLeaf_subset_carrier d hy)
  exact ⟨_, e ▸ hD.image_inter hx.1⟩

/-! ### Isotopy with respect to `γ` is an equivalence relation -/

/-- Every clasper is isotopic to itself. -/
theorem IsIsotopicRel.refl (G : BoxedClasper o γ) : G.IsIsotopicRel G := by
  refine ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun t => ?_, ?_⟩
  · rw [Diffeomorph.coe_refl, Set.image_id]
  · rw [Diffeomorph.coe_refl]
    exact G.isCarriedOnto_id

/-- Isotopy with respect to `γ` is symmetric: the isotopy run backwards, after the inverse of
its last member, carries the second clasper onto the first. -/
theorem IsIsotopicRel.symm {G G' : BoxedClasper o γ} (h : G.IsIsotopicRel G') :
    G'.IsIsotopicRel G := by
  obtain ⟨ψ, hψ, h0, hγ, hc⟩ := h
  have hsymm : (ψ 1).symm '' γ = γ := by
    conv_lhs => rw [← hγ 1]
    rw [Set.image_image]
    simp
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), ?_, ?_, fun t => ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (1 - p.1, (ψ 1).symm p.2)) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        ((ψ 1).symm.contMDiff.comp contMDiff_snd)
    exact hψ.comp h1
  · show (ψ 1).symm.trans (ψ (1 - 0)) = _
    rw [sub_zero, Diffeomorph.symm_trans_self]
  · show ((ψ 1).symm.trans (ψ (1 - t))) '' γ = γ
    rw [Diffeomorph.coe_trans, Set.image_comp, hsymm, hγ]
  · show G'.IsCarriedOnto G ((ψ 1).symm.trans (ψ (1 - 1)))
    rw [sub_self, h0, Diffeomorph.trans_refl]
    exact hc.symm fun x _ => (ψ 1).symm_apply_apply x

/-- Isotopy with respect to `γ` is transitive: the composites of the members of two isotopies
form an isotopy. -/
theorem IsIsotopicRel.trans {G G' G'' : BoxedClasper o γ} (h : G.IsIsotopicRel G')
    (h' : G'.IsIsotopicRel G'') : G.IsIsotopicRel G'' := by
  obtain ⟨ψ, hψ, h0, hγ, hc⟩ := h
  obtain ⟨ψ', hψ', h0', hγ', hc'⟩ := h'
  refine ⟨fun t => (ψ t).trans (ψ' t), ?_, ?_, fun t => ?_, ?_⟩
  · exact hψ'.comp (contMDiff_fst.prodMk hψ)
  · show (ψ 0).trans (ψ' 0) = _
    rw [h0, h0', Diffeomorph.trans_refl]
  · show ((ψ t).trans (ψ' t)) '' γ = γ
    rw [Diffeomorph.coe_trans, Set.image_comp, hγ, hγ']
  · show G.IsCarriedOnto G'' ((ψ 1).trans (ψ' 1))
    rw [Diffeomorph.coe_trans]
    exact hc.comp hc'

end BoxedClasper

end Clasper
