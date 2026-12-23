import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Zigzag

/-!
# Adjoints of degenerate edges

In a pinned bisimplicial space a unit and a counit with the triangle identities are invertible as
soon as one of the two sides is isomorphic to a degenerate edge; the other side is then isomorphic
to a degenerate edge as well.  No horizontal inverse is used: the two zigzags show that the unit,
carried to the other side, has a section and a retraction.

## Main results

* `HigherCat.Bridge.IsPinned.IsTriangleData.exists_iso_right`
* `HigherCat.Bridge.IsPinned.IsTriangleData.exists_iso_left`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W) {N : ℕ}
  {ω : levelPoint W N}

/-- Degenerate cells on opposite cells between objects give an invertible cell. -/
theorem isIso_degenerateCell (i i' : Fin (N + 1))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω))
    (κ' : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)) : IsIso (hW.degenerateCell i i' κ) :=
  ⟨hW.degenerateCell i' i κ', hW.degenerateCell_comp i i' κ κ',
    hW.degenerateCell_comp i' i κ' κ⟩

/-- The cell between the first ends of two edges given by a cell between the edges. -/
noncomputable def startCell {i j i' j' : Fin (N + 1)} (hij : i ≤ j) (hij' : i' ≤ j')
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i') ω) :=
  hW.face _ (levelMap_edge_vertex ω hij).1 (levelMap_edge_vertex ω hij').1 f

/-- The cell between the second ends of two edges given by a cell between the edges. -/
noncomputable def endCell {i j i' j' : Fin (N + 1)} (hij : i ≤ j) (hij' : i' ≤ j')
    (f : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')) :
    hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ j) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ j') ω) :=
  hW.face _ (levelMap_edge_vertex ω hij).2 (levelMap_edge_vertex ω hij').2 f

variable {ω : levelPoint W 4} {a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
  {b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso a] [IsIso b]
  {η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)} {ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}

/-- If the left adjoint is isomorphic to a degenerate edge, so is the right adjoint. -/
theorem IsTriangleData.exists_iso_right (h : hW.IsTriangleData a b η ε)
    (κ : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 2 2)) [IsIso κ] :
    ∃ x : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 2 3), IsIso x := by
  let k₁₂ := hW.startCell (by decide) (by decide) κ
  let k₂₁ := hW.startCell (by decide) (by decide) (inv κ)
  let k₁₃ := hW.startCell (by decide) (by decide) a
  let k₃₁ := hW.startCell (by decide) (by decide) (inv a)
  let d₁₂ := hW.degenerateCell 1 2 k₁₂
  let d₂₁ := hW.degenerateCell 2 1 k₂₁
  let d₂₃ := hW.degenerateCell 2 3 (k₂₁ ≫ k₁₃)
  have : IsIso d₂₁ := hW.isIso_degenerateCell 2 1 k₂₁ k₁₂
  have : IsIso d₂₃ := hW.isIso_degenerateCell 2 3 _ (k₃₁ ≫ k₁₂)
  let κ₁ : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 1 1) := κ ≫ d₂₁
  let ν := hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
    (by decide) (by decide) (by decide) (by decide) κ (𝟙 _)
  have : IsIso ν := ⟨hW.hcomp (ω := ω) (i := 2) (j := 2) (k := 3) (i' := 1) (j' := 2) (k' := 3)
    (by decide) (by decide) (by decide) (by decide) (inv κ) (𝟙 _),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hW.hcomp_id]⟩
  let x := η ≫ ν
  refine ⟨x, ?_⟩
  -- the right zigzag gives a section
  let s := hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 1)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) κ₁
  have : IsIso s := ⟨hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) (inv κ₁),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hW.hcomp_id]⟩
  let ε₁ := inv s ≫ ε
  have e₁ : hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 3) (i' := 1) (j' := 1) (k' := 3)
      (by decide) (by decide) (by decide) (by decide) κ₁ (inv ν) = 𝟙 _ := by
    rw [← Category.id_comp (inv ν), ← hW.hcomp_comp (i' := 2) (j' := 2) (k' := 3)
      (hij' := by decide) (hjk' := by decide)]
    refine Eq.trans ?_ (IsIso.hom_inv_id ν)
    exact congrArg (ν ≫ ·) (hW.hcomp_thin_left _ _ _ _)
  have hr : hW.rightZigzag η ε = ε₁ ≫ d₂₁ ≫ x := by
    have e₂ : hW.hcomp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) ε (𝟙 _) =
        hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 3) (i' := 2) (j' := 2) (k' := 3)
          (by decide) (by decide) (by decide) (by decide) ε₁ ν := by
      rw [← IsIso.hom_inv_id_assoc s ε, ← IsIso.inv_hom_id ν, ← hW.hcomp_comp (i' := 0) (j' := 1)
        (k' := 3) (hij' := by decide) (hjk' := by decide),
        hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
          (hjk' := by decide), e₁, hW.hcomp_id, Category.id_comp]
    rw [rightZigzag, e₂, hW.hcomp_comp, Category.id_comp, show η ≫ ν = x from rfl]
    have key := (hW.hcomp_comp (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 2) (j' := 2) (k' := 2)
      (i'' := 2) (j'' := 2) (k'' := 3) (hij := by decide) (hjk := by decide) (hij' := by decide)
      (hjk' := by decide) (hij'' := by decide) (hjk'' := by decide) (α := ε₁) (β := d₁₂)
      (α' := 𝟙 _) (β' := d₂₁ ≫ x)).symm
    rw [Category.comp_id, ← Category.assoc d₁₂ d₂₁, hW.degenerateCell_comp, Category.id_comp,
      hW.hcomp_id_left, hW.hcomp_thin_right] at key
    exact key
  have : IsSplitEpi x := ⟨⟨⟨inv b ≫ ε₁ ≫ d₂₁, by
    rw [Category.assoc, Category.assoc, ← hr, h.right, IsIso.inv_hom_id]⟩⟩⟩
  -- the left zigzag gives a retraction
  let H := hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 2) (j' := 3) (k' := 4)
    (by decide) (by decide) (by decide) (by decide)
    (hW.sourceCell (by decide) (by decide) (inv a) ≫ x) (𝟙 _)
  have hl : hW.leftZigzag a b η ε = H ≫ hW.copyCounit a b ε ≫ inv κ := by
    rw [leftZigzag]
    generalize hW.copyCounit a b ε = C
    have e₂ : hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) C =
        hW.hcomp (ω := ω) (i := 1) (j := 3) (k := 4) (i' := 2) (j' := 3) (k' := 4)
          (by decide) (by decide) (by decide) (by decide) ν (𝟙 _) ≫ C ≫ inv κ := by
      have ha := hW.hcomp_assoc (ω := ω) (i := 1) (j := 2) (k := 3) (l := 4) (i' := 2) (j' := 2)
        (k' := 3) (l' := 4) (hij := by decide) (hjk := by decide) (hij' := by decide)
        (hjk' := by decide) (by decide) (by decide) (α := κ) (β := 𝟙 _) (𝟙 _)
      rw [hW.hcomp_id] at ha
      rw [ha]
      conv_lhs =>
        rw [← IsIso.hom_inv_id κ, ← Category.id_comp C, ← hW.hcomp_comp (i' := 2) (j' := 2)
          (k' := 4) (hij' := by decide) (hjk' := by decide), ← Category.id_comp (inv κ),
          ← Category.comp_id C, ← hW.hcomp_comp (i' := 2) (j' := 2) (k' := 2)
          (hij' := by decide) (hjk' := by decide), hW.hcomp_id_left, hW.hcomp_id_right]
    rw [e₂, ← Category.assoc, hW.hcomp_comp, Category.assoc, show η ≫ ν = x from rfl,
      Category.id_comp]
  have hH : H ≫ hW.copyCounit a b ε ≫ inv κ ≫ a = 𝟙 _ := by
    have e := h.left
    rw [hl, ← IsIso.eq_inv_comp, Category.comp_id] at e
    rw [← IsIso.inv_hom_id a, ← e]
    simp only [Category.assoc]
  let ρ : hW.Cell (edgeOf W ω 3 4) (edgeOf W ω 3 3) := inv a ≫ κ ≫ d₂₃
  let R := hW.hcomp (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 2) (j' := 3) (k' := 3)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) ρ
  have : IsIso R := ⟨hW.hcomp (ω := ω) (i := 2) (j := 3) (k := 3) (i' := 2) (j' := 3) (k' := 4)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) (inv ρ),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hW.hcomp_id]⟩
  have hHR : H ≫ R = ρ ≫ hW.sourceCell (by decide) (by decide) (inv a) ≫ x := by
    rw [hW.hcomp_comp, Category.comp_id, Category.id_comp]
    conv_lhs =>
      rw [← Category.id_comp (hW.sourceCell (by decide) (by decide) (inv a) ≫ x),
        ← Category.comp_id ρ, ← hW.hcomp_comp (i' := 3) (j' := 3) (k' := 3)
        (hij' := by decide) (hjk' := by decide), hW.hcomp_id_left, hW.hcomp_id_right]
  have : IsIso (hW.sourceCell (by decide) (by decide) (inv a) :
      hW.Cell (edgeOf W ω 3 3) (edgeOf W ω 1 1)) :=
    hW.isIso_degenerateCell 3 1 _ k₁₃
  have : Mono x := by
    have hm : Mono (H ≫ R) := by
      have : IsSplitMono H := ⟨⟨⟨_, hH⟩⟩⟩
      infer_instance
    rw [hHR, ← Category.assoc] at hm
    rw [← IsIso.inv_hom_id_assoc (ρ ≫ hW.sourceCell (by decide) (by decide) (inv a)) x]
    infer_instance
  exact isIso_of_mono_of_isSplitEpi x

/-- If the right adjoint is isomorphic to a degenerate edge, so is the left adjoint. -/
theorem IsTriangleData.exists_iso_left (h : hW.IsTriangleData a b η ε)
    (ρ : hW.Cell (edgeOf W ω 2 3) (edgeOf W ω 2 2)) [IsIso ρ] :
    ∃ x : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 2), IsIso x := by
  let k₂₃ := hW.endCell (by decide) (by decide) (inv ρ)
  let k₃₂ := hW.endCell (by decide) (by decide) ρ
  let k₁₃ := hW.startCell (by decide) (by decide) a
  let k₃₁ := hW.startCell (by decide) (by decide) (inv a)
  let d₂₃ := hW.degenerateCell 2 3 k₂₃
  let d₃₂ := hW.degenerateCell 3 2 k₃₂
  let d₂₁ := hW.degenerateCell 2 1 (k₂₃ ≫ k₃₁)
  have : IsIso d₂₃ := hW.isIso_degenerateCell 2 3 k₂₃ k₃₂
  have : IsIso d₂₁ := hW.isIso_degenerateCell 2 1 _ (k₁₃ ≫ k₃₂)
  let ν := hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 3) (i' := 1) (j' := 2) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) ρ
  have : IsIso ν := ⟨hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 2) (i' := 1) (j' := 2) (k' := 3)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) (inv ρ),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hW.hcomp_id]⟩
  let x := η ≫ ν
  refine ⟨x, ?_⟩
  -- the right zigzag gives a retraction
  let G := hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 1) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (𝟙 _) x
  have hr : hW.rightZigzag η ε = G ≫ ε ≫ inv ρ := by
    have e₂ : hW.hcomp (ω := ω) (i := 0) (j := 2) (k := 3) (i' := 2) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) ε (𝟙 _) =
        hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 3) (i' := 0) (j' := 1) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) ν ≫ ε ≫ inv ρ := by
      have ha := hW.hcomp_assoc (ω := ω) (i := 0) (j := 1) (k := 2) (l := 3) (i' := 0) (j' := 1)
        (k' := 2) (l' := 2) (hij := by decide) (hjk := by decide) (hij' := by decide)
        (hjk' := by decide) (by decide) (by decide) (α := 𝟙 _) (β := 𝟙 _) ρ
      rw [hW.hcomp_id] at ha
      rw [← ha]
      conv_lhs =>
        rw [← IsIso.hom_inv_id ρ, ← Category.id_comp ε, ← hW.hcomp_comp (i' := 0) (j' := 2)
          (k' := 2) (hij' := by decide) (hjk' := by decide), ← Category.id_comp (inv ρ),
          ← Category.comp_id ε, ← hW.hcomp_comp (i' := 2) (j' := 2) (k' := 2)
          (hij' := by decide) (hjk' := by decide), hW.hcomp_id_left, hW.hcomp_id_right]
    rw [rightZigzag, e₂, ← Category.assoc, hW.hcomp_comp, show η ≫ ν = x from rfl,
      Category.id_comp]
  have hG : G ≫ ε ≫ inv ρ ≫ inv b = 𝟙 _ := by
    rw [← IsIso.hom_inv_id b]
    conv_rhs =>
      enter [1]
      rw [← h.right, hr]
    simp only [Category.assoc]
  let τ : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 1 1) := b ≫ ρ ≫ d₂₁
  let R := hW.hcomp (ω := ω) (i := 0) (j := 1) (k := 2) (i' := 1) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) τ (𝟙 _)
  have : IsIso R := ⟨hW.hcomp (ω := ω) (i := 1) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
    (by decide) (by decide) (by decide) (by decide) (inv τ) (𝟙 _),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hW.hcomp_id]⟩
  have hGR : G ≫ R = τ ≫ x := by
    rw [hW.hcomp_comp, Category.comp_id, Category.id_comp]
    conv_lhs =>
      rw [← Category.comp_id τ, ← Category.id_comp x, ← hW.hcomp_comp (i' := 1) (j' := 1)
        (k' := 1) (hij' := by decide) (hjk' := by decide), hW.hcomp_id_left, hW.hcomp_id_right]
  have : Mono x := by
    have hm : Mono (G ≫ R) := by
      have : IsSplitMono G := ⟨⟨⟨_, hG⟩⟩⟩
      infer_instance
    rw [hGR] at hm
    rw [← IsIso.inv_hom_id_assoc τ x]
    infer_instance
  -- the left zigzag gives a section
  let ρ₁ : hW.Cell (edgeOf W ω 2 3) (edgeOf W ω 3 3) := ρ ≫ d₂₃
  let s := hW.hcomp (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 3) (j' := 3) (k' := 4)
    (by decide) (by decide) (by decide) (by decide) ρ₁ (𝟙 _)
  have : IsIso s := ⟨hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 2) (j' := 3) (k' := 4)
    (by decide) (by decide) (by decide) (by decide) (inv ρ₁) (𝟙 _),
    by rw [hW.hcomp_comp, IsIso.hom_inv_id, Category.id_comp, hW.hcomp_id],
    by rw [hW.hcomp_comp, IsIso.inv_hom_id, Category.id_comp, hW.hcomp_id]⟩
  let C₁ := inv s ≫ hW.copyCounit a b ε
  have e₁ : hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 3) (i' := 1) (j' := 3) (k' := 3)
      (by decide) (by decide) (by decide) (by decide) (inv ν) ρ₁ = 𝟙 _ := by
    rw [← Category.id_comp (inv ν), ← hW.hcomp_comp (i' := 1) (j' := 2) (k' := 2)
      (hij' := by decide) (hjk' := by decide)]
    refine Eq.trans ?_ (IsIso.hom_inv_id ν)
    exact congrArg (ν ≫ ·) (hW.hcomp_thin_right _ _ _ _)
  have hl : hW.leftZigzag a b η ε =
      C₁ ≫ d₂₃ ≫ hW.sourceCell (by decide) (by decide) (inv a) ≫ x := by
    rw [leftZigzag]
    have e₂ : hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) (𝟙 _) (hW.copyCounit a b ε) =
        hW.hcomp (ω := ω) (i := 1) (j := 3) (k := 4) (i' := 1) (j' := 2) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) ν C₁ := by
      rw [← IsIso.inv_hom_id ν, ← IsIso.hom_inv_id_assoc s (hW.copyCounit a b ε),
        ← hW.hcomp_comp (i' := 1) (j' := 3) (k' := 4) (hij' := by decide) (hjk' := by decide),
        ← hW.hcomp_assoc (hij := by decide) (hjk := by decide) (hij' := by decide)
          (hjk' := by decide), e₁, hW.hcomp_id, Category.id_comp]
    rw [e₂, hW.hcomp_comp, Category.id_comp, Category.assoc, show η ≫ ν = x from rfl]
    generalize hW.sourceCell (by decide) (by decide) (inv a) ≫ x = y
    have key := (hW.hcomp_comp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 2) (j' := 2) (k' := 2)
      (i'' := 1) (j'' := 2) (k'' := 2) (hij := by decide) (hjk := by decide) (hij' := by decide)
      (hjk' := by decide) (hij'' := by decide) (hjk'' := by decide) (α := d₃₂) (β := C₁)
      (α' := d₂₃ ≫ y) (β' := 𝟙 _)).symm
    rw [Category.comp_id, ← Category.assoc d₃₂ d₂₃, hW.degenerateCell_comp, Category.id_comp,
      hW.hcomp_thin_left, hW.hcomp_id_right] at key
    exact key
  have : IsSplitEpi x := ⟨⟨⟨a ≫ C₁ ≫ d₂₃ ≫ hW.sourceCell (by decide) (by decide) (inv a), by
    simp only [Category.assoc]
    rw [← hl, h.left]⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi x

end HigherCat.Bridge.IsPinned
