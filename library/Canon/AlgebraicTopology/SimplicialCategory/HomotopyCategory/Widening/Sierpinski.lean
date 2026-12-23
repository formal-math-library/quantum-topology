import Canon.AlgebraicTopology.SimplicialCategory.HomotopyCategory

open CategoryTheory Topology

namespace HomotopyCategoryWidening.Sierpinski

/-- The Sierpinski space `Prop`, with open sets `∅`, `{True}` and everything, as an object of
`U`: it is first countable (`𝓝 True` is principal, `𝓝 False` is the top filter), hence sequential,
hence a k-space.

See more: May, A concise course in algebraic topology, Ch. 5, §1 (weak Hausdorff).
Catalogue: ht-def-homotopy-category-5. -/
def sierpinski : CompactlyGenerated.{0, 0} :=
  haveI : FirstCountableTopology Prop := ⟨fun p => by
    by_cases hp : p
    · rw [eq_true hp, nhds_true]
      infer_instance
    · rw [eq_false hp, nhds_false]
      infer_instance⟩
  CompactlyGenerated.of Prop

/-- The Sierpinski space is contractible: the constant map at `True` is homotopic to the identity
by `(t, p) ↦ p ∨ t < 1`, so it is homotopy equivalent to the point.

Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition
of CW space and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
def hequivPUnit : ContinuousMap.HomotopyEquiv sierpinski PUnit.{1} where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ (True : Prop)
  left_inv := ⟨{
    toFun := fun x : unitInterval × Prop => x.2 ∨ (x.1 : ℝ) < 1
    continuous_toFun := by
      refine continuous_Prop.2 (IsOpen.union ?_ ?_)
      · exact continuous_Prop.1 (continuous_snd : Continuous fun x : unitInterval × Prop => x.2)
      · exact isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    map_zero_left := fun p => by
      show (p ∨ ((0 : unitInterval) : ℝ) < 1) = True
      exact eq_true (Or.inr (by simp))
    map_one_left := fun p => by
      show (p ∨ ((1 : unitInterval) : ℝ) < 1) = p
      exact propext ⟨fun h => h.resolve_right (by simp), Or.inl⟩ }⟩
  right_inv := by
    have h : (ContinuousMap.const sierpinski PUnit.unit).comp
        (ContinuousMap.const PUnit.{1} (True : Prop)) = ContinuousMap.id PUnit.{1} := by
      ext
    rw [h]

/-- `HasCWHomotopyType` holds of the Sierpinski space: it is homotopy equivalent to the
point (a Hausdorff CW complex).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP; Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §5, definition
of CW space and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
theorem hasCWHomotopyType_sierpinski : CompactlyGenerated.HasCWHomotopyType sierpinski :=
  ⟨PUnit.{1}, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨hequivPUnit⟩⟩

/-- The Sierpinski space as an object of the library's `HoU`.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP; Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §5, definition
of CW space and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
def sierpinskiHo : CompactlyGenerated.HomotopyCategory.{0} :=
  ⟨⟨sierpinski, hasCWHomotopyType_sierpinski⟩⟩

/-- The source's assumption, which the library drops, fails at the Sierpinski space: it is not weak
Hausdorff, since
the image `{True}` of the map from the point (a compact Hausdorff space) is not closed.
See more: May, A concise course in algebraic topology, Ch. 5, §1 (weak Hausdorff).
Catalogue: ht-def-homotopy-category-5. -/
theorem not_weakHausdorff_sierpinski :
    ¬ ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, sierpinski)),
      IsClosed (Set.range g) := by
  intro h
  let g : C(PUnit.{1}, sierpinski) := ContinuousMap.const PUnit.{1} (True : Prop)
  have hr : Set.range g = ({True} : Set Prop) := by
    ext p
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · intro hp
      exact ⟨PUnit.unit, hp.symm⟩
  have hc : IsClosed ({True} : Set Prop) := hr ▸ h PUnit g
  have ho : ({True}ᶜ : Set Prop) ∈ 𝓝 False :=
    hc.isOpen_compl.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at ho
  exact (Set.eq_univ_iff_forall.1 ho True) rfl

/-- The point has CW homotopy type: it carries a CW structure, is homotopy equivalent to
itself, and is Hausdorff.

Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition of CW space
and HCWSP; Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §5, definition
of CW space and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
theorem hasCWHomotopyType_point :
    CompactlyGenerated.HasCWHomotopyType (CompactlyGenerated.of PUnit.{1}) :=
  ⟨PUnit.{1}, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

/-- The standard case recovered: in `HoU` the Sierpinski space is isomorphic to the point, an object
that May–Ponto admit (a Hausdorff CW complex, hence weak Hausdorff).
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition
of CW space and HCWSP.
Catalogue: ht-def-homotopy-category-5. -/
theorem nonempty_iso_point :
    Nonempty (sierpinskiHo ≅ (⟨⟨CompactlyGenerated.of PUnit.{1}, hasCWHomotopyType_point⟩⟩ :
        CompactlyGenerated.HomotopyCategory.{0})) := by
  let S : CompactlyGenerated.CWHomotopyType.{0} := ⟨sierpinski, hasCWHomotopyType_sierpinski⟩
  let P : CompactlyGenerated.CWHomotopyType.{0} :=
    ⟨CompactlyGenerated.of PUnit.{1}, hasCWHomotopyType_point⟩
  let f : S ⟶ P := ObjectProperty.homMk (CompactlyGenerated.ofHom hequivPUnit.toFun)
  let g : P ⟶ S := ObjectProperty.homMk (CompactlyGenerated.ofHom hequivPUnit.invFun)
  refine ⟨⟨CompactlyGenerated.toHomotopyCategory.map f,
    CompactlyGenerated.toHomotopyCategory.map g, ?_, ?_⟩⟩
  · exact (CompactlyGenerated.toHomotopyCategory.map_comp f g).symm.trans
      ((CategoryTheory.Quotient.sound CompactlyGenerated.homotopicRel (f₁ := f ≫ g) (f₂ := 𝟙 S)
        hequivPUnit.left_inv).trans (CompactlyGenerated.toHomotopyCategory.map_id S))
  · exact (CompactlyGenerated.toHomotopyCategory.map_comp g f).symm.trans
      ((CategoryTheory.Quotient.sound CompactlyGenerated.homotopicRel (f₁ := g ≫ f) (f₂ := 𝟙 P)
        hequivPUnit.right_inv).trans (CompactlyGenerated.toHomotopyCategory.map_id P))

end HomotopyCategoryWidening.Sierpinski
