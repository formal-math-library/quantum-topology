import Canon.Lemmas.BordismPresentation.StringNet.Chain.Coordinates
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Equalise
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Empty
import Canon.Lemmas.StringNet.StateSpace

/-!
# Moves between any two drawn decompositions

Two decompositions drawn on one surface are joined by moves: both are made regular and straight,
one is carried into the charts of the other, and both are cut by the same lines. So there is an
operator of the cylinder between them.

## Main results

* `BordismPresentation.StringNets.exists_isCylinderOperator`: the operator exists.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w v u s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

section Joined

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'}

theorem nonempty_darts [Nonempty S] (L : Layout σ M 1) : Nonempty D :=
  let ⟨f, _⟩ := L.cover (Classical.arbitrary S)
  ⟨(M.face_surjective f).choose⟩

/-- Pieces of two layouts over the same faces crossed by none of the lines of the sides are the
same, as soon as their insides meet. -/
theorem Layout.subset_of_isOneSided (L : Layout σ M 1) (L' : Layout σ M' 1)
    {Λ : Finset (ℂ →ᵃ[ℝ] ℝ)} {f : F} {f' : F'}
    (hone : ∀ φ ∈ Λ, IsOneSided φ (facePolygon M L.pos f))
    (hs' : ∀ d, M'.face d = f' → ∃ φ ∈ Λ, (∃ z, φ z ≠ 0) ∧ φ (L'.pos (d, 0)) = 0 ∧
      φ (L'.pos (nextDart M' d, 0)) = 0)
    {z : ℂ} (hz : z ∈ openFacePolygon M L.pos f) (hz' : z ∈ facePolygon M' L'.pos f') :
    facePolygon M L.pos f ⊆ facePolygon M' L'.pos f' ∧
      openFacePolygon M L.pos f ⊆ openFacePolygon M' L'.pos f' := by
  have hO := isOpen_openPolygon (next := nextPart (nextDart M)) (pos := L.pos)
    (L.isPolygon f).finite
  have hopen : openFacePolygon M L.pos f ⊆ openFacePolygon M' L'.pos f' := by
    rintro w hw ⟨d, r⟩ hd
    obtain rfl := Subsingleton.elim r 0
    obtain ⟨φ, hφ, hne, h0, h1⟩ := hs' d (mem_faceParts.1 hd)
    have hneq : L'.pos (d, 0) ≠ L'.pos (nextDart M' d, 0) := fun e => by
      have := (L'.isPolygon f').next_sub_ne_zero hd
      rw [nextPart_one, e, sub_self] at this
      exact this rfl
    obtain ⟨c, hc, heq⟩ := exists_height_eq_mul h0 h1 hneq hne
    have hh : ∀ x, sideHeight (nextPart (nextDart M')) L'.pos (d, 0) x = (c • φ) x := fun x => by
      rw [sideHeight, nextPart_one, heq]
      rfl
    have hone' : IsOneSided (c • φ) (facePolygon M L.pos f) := by
      rcases lt_or_gt_of_ne hc with hc | hc <;> rcases hone φ hφ with h | h
      · exact .inr fun x hx => mul_nonpos_of_nonpos_of_nonneg hc.le (h x hx)
      · exact .inl fun x hx => mul_nonneg_of_nonpos_of_nonpos hc.le (h x hx)
      · exact .inl fun x hx => mul_nonneg hc.le (h x hx)
      · exact .inr fun x hx => mul_nonpos_of_nonneg_of_nonpos hc.le (h x hx)
    have hne' : ∃ x, (c • φ) x ≠ 0 := hne.imp fun x hx => mul_ne_zero hc hx
    have hpos : 0 < (c • φ) z := by
      have := hz' (d, 0) hd
      rw [hh] at this
      exact this.lt_of_ne' (ne_zero_of_isOneSided hO openPolygon_subset hone' hne' hz)
    rw [hh]
    exact pos_of_isOneSided hO openPolygon_subset hone' hz hw hpos
  exact ⟨(L.isPolygon f).polygon_subset_closure.trans
    ((isClosed_polygon _).closure_subset_iff.2 (hopen.trans openPolygon_subset)), hopen⟩

open Classical in
/-- Regular straight layouts in the charts of one layout are joined to the same drawings. -/
theorem isJoined_of_subordinate [T2Space S] [Nonempty S] {G : Type t} {χ : G → ℂ → S}
    {P O : G → Set ℂ} (hχ : ∀ g g', ∀ z ∈ O g, ∀ z' ∈ P g', χ g z = χ g' z' → g' = g ∧ z' = z)
    (L : Layout σ M 1) (π : F → G) (hL : ∀ f, L.chart f = χ (π f) ∧
      facePolygon M L.pos f ⊆ P (π f) ∧ openFacePolygon M L.pos f ⊆ O (π f))
    (hinj : ∀ f, InjOn M.vert {d | M.face d = f})
    (L' : Layout σ M' 1) (π' : F' → G) (hL' : ∀ f, L'.chart f = χ (π' f) ∧
      facePolygon M' L'.pos f ⊆ P (π' f) ∧ openFacePolygon M' L'.pos f ⊆ O (π' f))
    (hinj' : ∀ f, InjOn M'.vert {d | M'.face d = f})
    {X Y : Drawing.{s, t} σ} (hX : L.IsJoinedTo X) (hY : L'.IsJoinedTo Y) : IsJoined X Y := by
  classical
  have : Fintype D := Fintype.ofFinite D
  have : Fintype D' := Fintype.ofFinite D'
  -- the lines of the sides of both
  let Λ : G → Finset (ℂ →ᵃ[ℝ] ℝ) := fun _ =>
    (Finset.univ : Finset (D × Fin 1)).image (sideLine (nextPart (nextDart M)) L.pos) ∪
      (Finset.univ : Finset (D' × Fin 1)).image (sideLine (nextPart (nextDart M')) L'.pos)
  have hs : L.SidesOn π Λ := fun d => by
    obtain ⟨j, hj, hpos⟩ := (L.isPolygon (M.face d)).strict (d, 0) (mem_faceParts.2 rfl)
    refine ⟨sideLine (nextPart (nextDart M)) L.pos (d, 0),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ⟨_, hpos.ne'⟩,
      sideHeight_pos _, ?_⟩
    rw [← nextPart_one]; exact sideHeight_pos_next _
  have hs' : L'.SidesOn π' Λ := fun d => by
    obtain ⟨j, hj, hpos⟩ := (L'.isPolygon (M'.face d)).strict (d, 0) (mem_faceParts.2 rfl)
    refine ⟨sideLine (nextPart (nextDart M')) L'.pos (d, 0),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ⟨_, hpos.ne'⟩,
      sideHeight_pos _, ?_⟩
    rw [← nextPart_one]; exact sideHeight_pos_next _
  obtain ⟨D₁, V₁, E₁, F₁, hfin₁, M₁, L₁, τ, href, hinj₁, hs₁, hone₁, hX₁⟩ :=
    L.exists_cut π Λ hinj hs X hX
  obtain ⟨D₂, V₂, E₂, F₂, hfin₂, M₂, L₂, τ', href', hinj₂, hs₂, hone₂, hY₂⟩ :=
    L'.exists_cut π' Λ hinj' hs' Y hY
  have hsub₁ : ∀ f, L₁.chart f = χ (π (τ f)) ∧ facePolygon M₁ L₁.pos f ⊆ P (π (τ f)) ∧
      openFacePolygon M₁ L₁.pos f ⊆ O (π (τ f)) := fun f =>
    ⟨(href f).1.trans (hL _).1, (href f).2.1.trans (hL _).2.1, (href f).2.2.trans (hL _).2.2⟩
  have hsub₂ : ∀ f, L₂.chart f = χ (π' (τ' f)) ∧ facePolygon M₂ L₂.pos f ⊆ P (π' (τ' f)) ∧
      openFacePolygon M₂ L₂.pos f ⊆ O (π' (τ' f)) := fun f =>
    ⟨(href' f).1.trans (hL' _).1, (href' f).2.1.trans (hL' _).2.1, (href' f).2.2.trans (hL' _).2.2⟩
  have := nonempty_darts L₁
  refine L₁.isJoined_of_sameCells L₂ hinj₁ hinj₂ (fun f => ?_) (fun f => ?_) hX₁ hY₂
  · obtain ⟨z, hz⟩ := (L₁.isPolygon f).openPolygon_nonempty
    obtain ⟨f', w, hw, e⟩ := L₂.cover (L₁.chart f z)
    rw [(hsub₁ f).1, (hsub₂ f').1] at e
    obtain ⟨e1, e2⟩ := hχ _ _ z ((hsub₁ f).2.2 hz) w ((hsub₂ f').2.1 hw) e.symm
    rw [e2] at hw
    obtain ⟨h1, h2⟩ := L₁.subset_of_isOneSided L₂ (hone₁ f)
      (fun d _ => hs₂ d) hz hw
    obtain ⟨h3, h4⟩ := L₂.subset_of_isOneSided L₁ (hone₂ f')
      (fun d _ => hs₁ d) (h2 hz) (openPolygon_subset hz)
    exact ⟨f', by rw [(hsub₁ f).1, (hsub₂ f').1, e1], h1.antisymm h3, h2.antisymm h4⟩
  · obtain ⟨z, hz⟩ := (L₂.isPolygon f).openPolygon_nonempty
    obtain ⟨f', w, hw, e⟩ := L₁.cover (L₂.chart f z)
    rw [(hsub₂ f).1, (hsub₁ f').1] at e
    obtain ⟨e1, e2⟩ := hχ _ _ z ((hsub₂ f).2.2 hz) w ((hsub₁ f').2.1 hw) e.symm
    rw [e2] at hw
    obtain ⟨h1, h2⟩ := L₂.subset_of_isOneSided L₁ (hone₂ f)
      (fun d _ => hs₁ d) hz hw
    obtain ⟨h3, h4⟩ := L₁.subset_of_isOneSided L₂ (hone₁ f')
      (fun d _ => hs₂ d) (h2 hz) (openPolygon_subset hz)
    exact ⟨f', by rw [(hsub₂ f).1, (hsub₁ f').1, e1], h1.antisymm h3, h2.antisymm h4⟩

end Joined

/-- Any two drawings on a surface with points are joined. -/
theorem isJoined [T2Space S] [Nonempty S] (X Y : Drawing.{s, t} σ) : IsJoined X Y := by
  have key : ∀ Z : Drawing.{s, t} σ, ∃ (D' V' E' F' : Type t) (_ : Finite D') (_ : Nonempty D')
      (M' : CombinatorialMapB D' V' E' F') (L' : Layout σ M' 1),
      (∀ f, InjOn M'.vert {d | M'.face d = f}) ∧ L'.IsJoinedTo Z := fun Z => by
    obtain ⟨L, hL⟩ := exists_layout_of_decomposition Z.decomposition
    have : Nonempty Z.D := by
      obtain ⟨f, -⟩ := L.cover (Classical.arbitrary S)
      exact ⟨(Z.map.face_surjective f).choose⟩
    refine L.exists_regular Z ⟨Z.orientation, Z.base, ?_⟩
    exact (L.isJoined_of_paths Z.decomposition (fun a t ht => (hL a t ht).symm) Z.orientation).symm
  obtain ⟨D₁, V₁, E₁, F₁, _, _, M₁, L₁, hinj₁, hX⟩ := key X
  obtain ⟨D₂, V₂, E₂, F₂, _, _, M₂, L₂, hinj₂, hY⟩ := key Y
  obtain ⟨D₃, V₃, E₃, F₃, _, M₃, L₃, π, hsub, hinj₃, hX₃⟩ :=
    L₁.exists_subordinate L₂ hinj₁ X hX
  exact isJoined_of_subordinate (fun g g' z hz z' hz' e => L₂.eq_of_open g g' z hz z' hz' e)
    L₃ π hsub hinj₃ L₂ id (fun f => ⟨rfl, Subset.rfl, Subset.rfl⟩) hinj₂ hX₃ hY

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [IsAlgClosed k] [CharZero k]
  [IsSpherical C] [IsFusion k C] in
/-- Between surfaces without cells there is a map of the state spaces that takes products of colours
to products of colours. -/
theorem exists_labelIncl_eq_of_isEmpty {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    (M : CombinatorialMapB D V E F) (o : _root_.StringNet.Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (M' : CombinatorialMapB D' V' E' F')
    (o' : _root_.StringNet.Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    [IsEmpty F] [IsEmpty E'] [IsEmpty F'] :
    ∃ f : _root_.StringNet.stateSpace k C M o base →ₗ[k]
        _root_.StringNet.stateSpace k C M' o' base',
      ∀ l ψ l' ψ', f (_root_.StringNet.labelIncl k C M o base.1 l
          (PiTensorProduct.tprod k ψ : _root_.StringNet.labelSpace k C M o base.1 l)) =
        _root_.StringNet.labelIncl k C M' o' base'.1 l'
          (PiTensorProduct.tprod k ψ' : _root_.StringNet.labelSpace k C M' o' base'.1 l') := by
  let l₀ : E' → SimpleClass C := isEmptyElim
  -- the tensor product over no faces is the ground field
  let g : ∀ l, _root_.StringNet.labelSpace k C M o base.1 l →ₗ[k]
      _root_.StringNet.labelSpace k C M' o' base'.1 l₀ := fun l =>
    (PiTensorProduct.isEmptyEquiv F').symm.toLinearMap ∘ₗ
      (PiTensorProduct.isEmptyEquiv F).toLinearMap
  refine ⟨_root_.StringNet.stateSpaceMap (fun _ => l₀) g, fun l ψ l' ψ' => ?_⟩
  obtain rfl : l₀ = l' := funext isEmptyElim
  refine (_root_.StringNet.stateSpaceMap_labelIncl _ g l _).trans
    (congrArg (_root_.StringNet.labelIncl k C M' o' base'.1 l₀) ?_)
  show (PiTensorProduct.isEmptyEquiv F').symm (PiTensorProduct.isEmptyEquiv F
    (PiTensorProduct.tprod k ψ)) = PiTensorProduct.tprod k ψ'
  rw [LinearEquiv.symm_apply_eq, PiTensorProduct.isEmptyEquiv_apply_tprod,
    PiTensorProduct.isEmptyEquiv_apply_tprod]

/-- **There is an operator of the cylinder between any two decompositions of a surface.** -/
theorem exists_isCylinderOperator [T2Space S] {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (Δ' : CellDecomposition σ M' base')
    (o' : _root_.StringNet.Orientation M') : ∃ f, IsCylinderOperator k r Dg Δ o Δ' o' f := by
  rcases isEmpty_or_nonempty S with hS | hS
  · obtain ⟨-, -, -, hF⟩ := isEmpty_cells Δ
    obtain ⟨-, -, hE', hF'⟩ := isEmpty_cells Δ'
    obtain ⟨f, hf⟩ := exists_labelIncl_eq_of_isEmpty k (C := C) M o base M' o' base'
    exact ⟨f, .empty Δ o Δ' o' f hS hf⟩
  · exact ((isJoined (Drawing.of Δ o) (Drawing.of Δ' o')).exists_isCylinderOperator_iff k r Dg Δ
      o).1 ⟨_, .product Δ o⟩

end BordismPresentation.StringNets
