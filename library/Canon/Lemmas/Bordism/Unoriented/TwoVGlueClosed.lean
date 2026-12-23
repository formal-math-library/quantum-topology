/-
Vertical gluings of bordisms between closed bordisms exist.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueCarrier

/-!
# Vertical gluings of bordisms between closed bordisms

When the manifolds `M` and `N` are empty, the bordisms from `M` to `N` are closed manifolds and
a bordism between two of them has a source face and a target face but no sides.  For such
bordisms `W₁ : TwoBordism S T` and `W₂ : TwoBordism T U` the glued space
`Unoriented.BordismB.TwoBordism.VGlueCarrier W₁ W₂`, with the collar of the source of `W₁` and
the collar of the target of `W₂`, is a bordism from `S` to `U`
(`Unoriented.BordismB.TwoBordism.vglueOfIsEmpty`), and it is a vertical gluing of `W₁` and `W₂`
(`Unoriented.BordismB.TwoBordism.isVGluing_vglueOfIsEmpty`).  So any two such bordisms have a
vertical gluing (`Unoriented.BordismB.TwoBordism.exists_isVGluing_of_isEmpty`), and any two
classes of such bordisms have a vertical composite
(`Unoriented.BordismB.TwoBordism.Class.exists_isVComp_of_isEmpty`), which does not depend on the
maps of the segment (`Unoriented.BordismB.TwoBordism.Class.IsVComp.of_isEmpty`).
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T U : BordismB M N}

/-- The cylinder over an empty manifold is empty. -/
theorem isEmpty_cylinder_carrier (M : ClosedManifold m) [IsEmpty M.carrier] :
    IsEmpty (BordismB.cylinder M).carrier :=
  ⟨fun c => isEmptyElim (cylinderDiffeomorph M c).2⟩

/-- A bordism between empty manifolds has no boundary. -/
theorem _root_.Unoriented.BordismB.boundary_eq_empty_of_isEmpty [IsEmpty M.carrier]
    [IsEmpty N.carrier] (T : BordismB M N) : (𝓡∂ (m + 1)).boundary T.carrier = ∅ := by
  rw [T.boundary_eq]
  ext w
  simp only [mem_union, mem_image, mem_empty_iff_false, iff_false, not_or]
  exact ⟨fun ⟨p, _⟩ => isEmptyElim p.2, fun ⟨p, _⟩ => isEmptyElim p.2⟩

variable [IsEmpty M.carrier] [IsEmpty N.carrier]

/-- The vertical gluing of two bordisms between closed bordisms: for empty `M` and `N`, the
union of `W₁` and `W₂` in which the target face of `W₁` is identified with the source face of
`W₂`, with the collar of the source of `W₁` and the collar of the target of `W₂`.  There are no
sides. -/
def vglueOfIsEmpty (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) : TwoBordism S U where
  carrier := VGlueCarrier W₁ W₂
  sourceCollar p := vglueInl W₁ W₂ (W₁.sourceCollar p)
  targetCollar p := vglueInr W₁ W₂ (W₂.targetCollar p)
  inCollar p := (isEmpty_cylinder_carrier M).elim p.2
  outCollar p := (isEmpty_cylinder_carrier N).elim p.2
  isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_vglueInl_sourceCollar W₁ W₂
  injective_sourceCollar := (injective_vglueInl W₁ W₂).comp W₁.injective_sourceCollar
  isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_vglueInr_targetCollar W₁ W₂
  injective_targetCollar := (injective_vglueInr W₁ W₂).comp W₂.injective_targetCollar
  isLocalDiffeomorph_inCollar p := (isEmpty_cylinder_carrier M).elim p.2
  injective_inCollar p := (isEmpty_cylinder_carrier M).elim p.2
  isLocalDiffeomorph_outCollar p := (isEmpty_cylinder_carrier N).elim p.2
  injective_outCollar p := (isEmpty_cylinder_carrier N).elim p.2
  disjoint_range_sourceCollar_targetCollar := disjoint_range_vglue_sourceCollar_targetCollar W₁ W₂
  disjoint_range_inCollar_outCollar := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -⟩
    exact (isEmpty_cylinder_carrier M).elim p.2
  exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
  exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
  exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
  exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
  boundary_eq := by
    have hM := isEmpty_cylinder_carrier M
    have hN := isEmpty_cylinder_carrier N
    have hsides : ∀ (V : TwoBordism S T) (w : V.carrier),
        w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary V.carrier ↔
          w ∈ V.sourceCollar '' {p | p.1.1 0 = 0} ∨ w ∈ V.targetCollar '' {p | p.1.1 0 = 0} := by
      intro V w
      rw [V.boundary_eq]
      simp
    have hsides' : ∀ (V : TwoBordism T U) (w : V.carrier),
        w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary V.carrier ↔
          w ∈ V.sourceCollar '' {p | p.1.1 0 = 0} ∨ w ∈ V.targetCollar '' {p | p.1.1 0 = 0} := by
      intro V w
      rw [V.boundary_eq]
      simp
    ext x
    rw [mem_boundary_vglue_iff, boundary_eq_empty_of_isEmpty T]
    simp only [mem_empty_iff_false, false_and, exists_false, or_false, union_empty, mem_union,
      Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)]
    constructor
    · rintro (⟨w, hw, hb, rfl⟩ | ⟨w, hw, hb, rfl⟩)
      · rcases (hsides W₁ w).1 hb with ⟨p, hp, rfl⟩ | h
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact absurd h hw
      · rcases (hsides' W₂ w).1 hb with h | ⟨p, hp, rfl⟩
        · exact absurd h hw
        · exact Or.inr ⟨p, hp, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · refine Or.inl ⟨W₁.sourceCollar p, ?_, (hsides W₁ _).2 (Or.inl ⟨p, hp, rfl⟩), rfl⟩
        rintro ⟨q, -, hq⟩
        exact W₁.sourceCollar_ne_targetCollar p q hq.symm
      · refine Or.inr ⟨W₂.targetCollar p, ?_, (hsides' W₂ _).2 (Or.inr ⟨p, hp, rfl⟩), rfl⟩
        rintro ⟨q, -, hq⟩
        exact W₂.sourceCollar_ne_targetCollar q p hq

/-- Maps of the cylinder over an empty manifold present it as a gluing of two copies of
itself, whatever the maps are. -/
theorem _root_.Unoriented.BordismB.isGluing_cylinder_of_isEmpty (M : ClosedManifold m)
    [IsEmpty M.carrier] (g₁ g₂ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier) :
    IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M) g₁ g₂ := by
  have hM := isEmpty_cylinder_carrier M
  refine IsGluing.mk (continuous_of_discreteTopology) (continuous_of_discreteTopology)
    (fun c => hM.elim c) (fun c => hM.elim c) (Subsingleton.elim _ _) (fun c => hM.elim c)
    (fun c => hM.elim c) (fun c => hM.elim c) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩

/-- For empty `M` and `N`, the glued bordism is a vertical gluing of the two bordisms, for any
pair of maps of the segment: there are no sides to be glued. -/
theorem isVGluing_vglueOfIsEmpty (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (W₁ : TwoBordism S T)
    (W₂ : TwoBordism T U) :
    IsVGluing k₁ k₂ W₁ W₂ (vglueOfIsEmpty W₁ W₂) (vglueInl W₁ W₂) (vglueInr W₁ W₂) :=
  ⟨⟨continuous_vglueInl W₁ W₂, continuous_vglueInr W₁ W₂⟩,
    ⟨injective_vglueInl W₁ W₂, injective_vglueInr W₁ W₂⟩,
    ⟨range_vglueInl_union_range_vglueInr W₁ W₂, vglueInl_eq_vglueInr_iff W₁ W₂⟩,
    isLocalDiffeomorphAt_vglueInl W₁ W₂, isLocalDiffeomorphAt_vglueInr W₁ W₂,
    fun q => isLocalDiffeomorphAt_verticalBicollar_vglue W₁ W₂ (0, q),
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩,
    isGluing_cylinder_of_isEmpty M _ _, isGluing_cylinder_of_isEmpty N _ _,
    1, one_pos, fun p => (isEmpty_cylinder_carrier M).elim p.2,
    fun p => (isEmpty_cylinder_carrier M).elim p.2,
    fun p => (isEmpty_cylinder_carrier N).elim p.2,
    fun p => (isEmpty_cylinder_carrier N).elim p.2⟩

/-- Any two bordisms between closed bordisms which share a face have a vertical gluing. -/
theorem exists_isVGluing_of_isEmpty (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂ :=
  ⟨vglueOfIsEmpty W₁ W₂, vglueInl W₁ W₂, vglueInr W₁ W₂, isVGluing_vglueOfIsEmpty k₁ k₂ W₁ W₂⟩

/-- For empty `M` and `N` the maps of the segment play no role in a vertical gluing: there are
no sides to be glued. -/
theorem IsVGluing.of_isEmpty {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {W₁ : TwoBordism S T}
    {W₂ : TwoBordism T U} {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) : IsVGluing k₁' k₂' W₁ W₂ X j₁ j₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, isGluing_cylinder_of_isEmpty M _ _, isGluing_cylinder_of_isEmpty N _ _,
    1, one_pos, fun p => (isEmpty_cylinder_carrier M).elim p.2,
    fun p => (isEmpty_cylinder_carrier M).elim p.2,
    fun p => (isEmpty_cylinder_carrier N).elim p.2,
    fun p => (isEmpty_cylinder_carrier N).elim p.2⟩

/-- For empty `M` and `N` the vertical composition of classes does not depend on the maps of
the segment. -/
theorem Class.IsVComp.of_isEmpty {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {f : Class S T}
    {g : Class T U} {h : Class S U} (H : Class.IsVComp k₁ k₂ f g h)
    (k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) : Class.IsVComp k₁' k₂' f g h := by
  obtain ⟨W₁, W₂, X, j₁, j₂, hf, hg, hh, hX⟩ := H
  exact ⟨W₁, W₂, X, j₁, j₂, hf, hg, hh, hX.of_isEmpty k₁' k₂'⟩

/-- Any two classes of bordisms between closed bordisms which share a face have a vertical
composite. -/
theorem Class.exists_isVComp_of_isEmpty (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (f : Class S T) (g : Class T U) : ∃ h : Class S U, Class.IsVComp k₁ k₂ f g h := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  exact ⟨Class.mk (vglueOfIsEmpty W₁ W₂), W₁, W₂, vglueOfIsEmpty W₁ W₂, vglueInl W₁ W₂,
    vglueInr W₁ W₂, rfl, rfl, rfl, isVGluing_vglueOfIsEmpty k₁ k₂ W₁ W₂⟩

end TwoBordism

end BordismB

end

end Unoriented
