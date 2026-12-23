import Canon.Lemmas.DefectTQFT.VectorTheory.RowLabels

/-!
# The values of stacked and juxtaposed drawings

A drawing in the cube whose ribbons carry basis indices has a matrix: its entries are the sums, over
the labels with given indices at the bottom and at the top, of the products of the entries of the
coupons.  Stacks of drawings have products of matrices.

## Main definitions

* `RibbonDiagramB.VectorSpaces.drawnValue D a b`: the entries of a drawing.

## Main results

* `RibbonDiagramB.VectorSpaces.drawnValue_stack`: the entries of a stack.
* `RibbonDiagramB.VectorSpaces.drawnValue_tensor`: the entries of a juxtaposition.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe u

noncomputable section

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k] {X Y Z W : Row k}

/-- The entry of a drawing at indices of the rows at its bottom and at its top. -/
def drawnValue (D : Diagram (boundary X) (boundary Y)) (a : Index X) (b : Index Y) : k :=
  D.network.value fun c => (rowPoints X 0).map c = flat a ∧ (rowPoints Y 1).map c = flat b

theorem map_rowPoints (X : Row k) (t : ℝ) (c : ℝ × ℝ × ℝ → ℕ) :
    (rowPoints X t).map c = List.ofFn fun j : Fin (ends X).length => c (1 / 2, rowY X j, t) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · rw [List.length_map, length_rowPoints, List.length_ofFn]
  · simp only [rowPoints, List.getElem_map, List.getElem_ofFn]
    rfl

/-- The indices of a row as a function on its entries. -/
def entryIndex (a : Index X) (j : Fin (ends X).length) : ℕ :=
  (flat a)[j.1]'(j.2.trans_eq (forall₂_flat a).length_eq.symm)

theorem ofFn_entryIndex (a : Index X) : List.ofFn (entryIndex a) = flat a :=
  List.ext_getElem ((List.length_ofFn).trans (forall₂_flat a).length_eq.symm) fun i h₁ h₂ => by
    rw [List.getElem_ofFn]
    rfl

theorem entryIndex_injective : Function.Injective (entryIndex : Index X → _) := fun a b h =>
  flat_injective (by rw [← ofFn_entryIndex, ← ofFn_entryIndex, h])

theorem map_rowPoints_eq_flat_iff {t : ℝ} {c : ℝ × ℝ × ℝ → ℕ} {a : Index X} :
    (rowPoints X t).map c = flat a ↔
      c ∘ (fun j : Fin (ends X).length => (1 / 2, rowY X j, t)) = entryIndex a := by
  rw [map_rowPoints, ← ofFn_entryIndex, List.ofFn_inj]
  rfl

theorem onPoints_comp_eqOn {F : Set ((ℝ × ℝ × ℝ) × ℕ)} {l : List (ℝ × ℝ × ℝ)}
    (hl : ∀ p ∈ l, p ∈ Prod.fst '' F) (c : ℝ × ℝ × ℝ → ℕ) :
    l.map (DefectTQFT.onPoints F c) = l.map c :=
  List.map_congr_left fun p hp => DefectTQFT.onPoints_apply (hl p hp) c

theorem isCompact_points (D : Diagram (boundary X) (boundary Y)) :
    IsCompact (Prod.fst '' D.network.points) := by
  rw [D.image_fst_points_network]
  exact isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous

theorem height_mem (D : Diagram (boundary X) (boundary Y)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Prod.fst '' D.network.points) : p.2.2 ∈ Icc (0 : ℝ) 1 := by
  rw [D.image_fst_points_network] at hp
  exact (D.mem_openSquare_and_mem_Icc_of_mem_support (.inl hp)).2

/-- The curves of a stack are glued from those of its halves. -/
theorem isGlued_stack {F : Diagram (boundary X) (boundary Y)}
    {G : Diagram (boundary Y) (boundary Z)} {H : Diagram (boundary X) (boundary Z)}
    (hH : H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true)) :
    DefectTQFT.IsGlued H.network.points F.network.points G.network.points (squeeze false)
      (squeeze true) (fun j : Fin (ends Y).length => (1 / 2, rowY Y j, 1))
      fun j : Fin (ends Y).length => (1 / 2, rowY Y j, 0) where
  eq := Diagram.points_network_eq_union hH
  isCompact₁ := isCompact_points F
  isCompact₂ := isCompact_points G
  continuousOn₁ := (contDiff_squeeze false).continuous.continuousOn
  continuousOn₂ := (contDiff_squeeze true).continuous.continuousOn
  injOn₁ := (squeeze_injective false).injOn
  injOn₂ := (squeeze_injective true).injOn
  mem₁ j := ⟨_, mem_points_top F _ ((mem_boundary_pts_iff Y).2 ⟨j, rfl⟩), rfl⟩
  mem₂ j := ⟨_, mem_points_bottom G _ ((mem_boundary_pts_iff Y).2 ⟨j, rfl⟩), rfl⟩
  comm j := by simp [squeeze, level]
  exists_eq p hp q hq e := by
    obtain ⟨h₁, h₂, h₃⟩ := squeeze_cross e
    have hp₁ := height_mem F hp
    have hq₀ := height_mem G hq
    obtain ⟨a, ha, rfl⟩ := F.exists_mem_pts hp (top := true)
      (show p.2.2 = 1 by linarith [hp₁.2, hq₀.1])
    obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff Y).1 ha
    exact ⟨j, rfl, Prod.ext h₁ (Prod.ext h₂ (show (0 : ℝ) = q.2.2 by linarith [hp₁.2, hq₀.1]))⟩

theorem plaque_ne_squeeze {F : Diagram (boundary X) (boundary Y)}
    {G : Diagram (boundary Y) (boundary Z)} :
    ∀ q₁ ∈ F.network.coupons, ∀ q₂ ∈ G.network.coupons,
      Disjoint (squeeze false '' q₁.1) (squeeze true '' q₂.1) := by
  rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, e⟩
  have h := (squeeze_cross e.symm).2.2
  linarith [(F.plaque_mem_openCube c q hq).2.2, (G.plaque_mem_openCube c' q' hq').2.1]

/-- **The entries of a stack** are those of the product of the matrices. -/
theorem drawnValue_stack {F : Diagram (boundary X) (boundary Y)}
    {G : Diagram (boundary Y) (boundary Z)} {H : Diagram (boundary X) (boundary Z)}
    (hH : H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true)) (a : Index X)
    (b : Index Z) : drawnValue H a b = ∑ y : Index Y, drawnValue F a y * drawnValue G y b := by
  have hs : ∀ b, Differentiable ℝ (squeeze b) := fun b =>
    (contDiff_squeeze b).differentiable (by simp)
  have h₀ : ∀ (l : List (ℝ × ℝ × ℝ)) (c : ℝ × ℝ × ℝ → ℕ), (∀ p ∈ l, p.2.2 = 0) →
      l.map (c ∘ squeeze false) = l.map c := fun l c h => List.map_congr_left fun p hp =>
    congrArg c (Prod.ext rfl (Prod.ext rfl (by simp [squeeze, level, h p hp])))
  have h₁ : ∀ (l : List (ℝ × ℝ × ℝ)) (c : ℝ × ℝ × ℝ → ℕ), (∀ p ∈ l, p.2.2 = 1) →
      l.map (c ∘ squeeze true) = l.map c := fun l c h => List.map_congr_left fun p hp =>
    congrArg c (Prod.ext rfl (Prod.ext rfl (by simp [squeeze, level, h p hp])))
  refine (DefectTQFT.Network.value_of_isGlued (isGlued_stack hH) F.isRegular_network
    G.isRegular_network (squeeze_injective false).injOn (squeeze_injective true).injOn
    (Diagram.coupons_network_eq_union (hs false) (squeeze_injective false) (hs true)
      (squeeze_injective true) hH (squeeze_ne G false) (squeeze_ne F true)) plaque_ne_squeeze
    (P₁ := fun c => (rowPoints X 0).map c = flat a)
    (P₂ := fun c => (rowPoints Z 1).map c = flat b) fun c _ => ?_).trans ?_
  · rw [onPoints_comp_eqOn fun p hp => ((mem_rowPoints_zero_iff F).1 hp).1,
      onPoints_comp_eqOn fun p hp => ((mem_rowPoints_one_iff G).1 hp).1,
      h₀ _ _ fun p hp => ((mem_rowPoints_zero_iff F).1 hp).2,
      h₁ _ _ fun p hp => ((mem_rowPoints_one_iff G).1 hp).2]
  · rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ univ (range (entryIndex (X := Y)))
      fun m hm => ?_, finsum_mem_range entryIndex_injective, finsum_eq_sum_of_fintype]
    · exact Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·)
        (congrArg _ (funext fun c => propext (and_congr Iff.rfl map_rowPoints_eq_flat_iff.symm)))
        (congrArg _ (funext fun c => propext
          (and_comm.trans (and_congr map_rowPoints_eq_flat_iff.symm Iff.rfl))))
    · refine iff_of_true trivial ?_
      obtain ⟨c, ⟨hc, -, rfl⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero
        (left_ne_zero_of_mul (Function.mem_support.1 hm))
      obtain ⟨y, hy⟩ := exists_map_eq_flat (mem_points_top F) hc
      exact ⟨y, (map_rowPoints_eq_flat_iff.1 hy.symm).symm⟩

/-- The map that places a diagram on the left or on the right of a juxtaposition. -/
abbrev side (b : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  Block.tube fun _ => if b then Block.rHalf else Block.lHalf

theorem side_apply (b : Bool) (p : ℝ × ℝ × ℝ) :
    side b p = (p.1, (level b + p.2.1) / 2, p.2.2) := by
  cases b <;> simp [side, Block.tube, Block.app, Block.lHalf, Block.rHalf, Block.rect, level] <;>
    ring

theorem side_injective (b : Bool) : Function.Injective (side b) := by
  cases b
  exacts [Block.tube_const_injective (by simp [Block.lHalf]),
    Block.tube_const_injective (by simp [Block.rHalf])]

theorem rowPoints_tensor (X Z : Row k) (t : ℝ) : rowPoints (X.tensor Z) t =
    (rowPoints X t).map (side false) ++ (rowPoints Z t).map (side true) := by
  simp only [rowPoints, places, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun m _ => ?_) (List.map_congr_left fun m _ => ?_)
  · simp only [Function.comp_apply, side_apply, Block.app_comp]
    simp [Block.app, Block.lHalf, Block.rect, level]
    ring
  · simp only [Function.comp_apply, side_apply, Block.app_comp]
    simp [Block.app, Block.rHalf, Block.rect, level]
    ring

theorem width_mem (D : Diagram (boundary X) (boundary Y)) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Prod.fst '' D.network.points) : p.2.1 ∈ Ioo (0 : ℝ) 1 := by
  rw [D.image_fst_points_network] at hp
  exact (D.mem_openSquare_and_mem_Icc_of_mem_support (.inl hp)).1.2

theorem side_ne {p q : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Ioo (0 : ℝ) 1) (hq : q.2.1 ∈ Ioo (0 : ℝ) 1) :
    side false p ≠ side true q := fun e => by
  have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  simp only [side_apply, level, Bool.false_eq_true, if_false, if_true] at h
  linarith [hp.2, hq.1]

/-- The curves of a juxtaposition are those of its parts. -/
theorem isGlued_tensor {F : Diagram (boundary X) (boundary Y)}
    {G : Diagram (boundary Z) (boundary W)}
    {H : Diagram (boundary (X.tensor Z)) (boundary (Y.tensor W))}
    (hH : H.figure = F.figure.map (side false) ⊔ G.figure.map (side true)) :
    DefectTQFT.IsGlued H.network.points F.network.points G.network.points (side false) (side true)
      (Empty.elim : Empty → ℝ × ℝ × ℝ) (Empty.elim : Empty → ℝ × ℝ × ℝ) where
  eq := Diagram.points_network_eq_union hH
  isCompact₁ := isCompact_points F
  isCompact₂ := isCompact_points G
  continuousOn₁ := (Block.contDiff_tube_const _).continuous.continuousOn
  continuousOn₂ := (Block.contDiff_tube_const _).continuous.continuousOn
  injOn₁ := (side_injective false).injOn
  injOn₂ := (side_injective true).injOn
  mem₁ m := m.elim
  mem₂ m := m.elim
  comm m := m.elim
  exists_eq _ hp _ hq e := (side_ne (width_mem F hp) (width_mem G hq) e).elim

/-- **The entries of a juxtaposition** are the products of the entries of its parts. -/
theorem drawnValue_tensor {F : Diagram (boundary X) (boundary Y)}
    {G : Diagram (boundary Z) (boundary W)}
    {H : Diagram (boundary (X.tensor Z)) (boundary (Y.tensor W))}
    (hH : H.figure = F.figure.map (side false) ⊔ G.figure.map (side true)) (a : Index X)
    (b : Index Y) (a' : Index Z) (b' : Index W) :
    drawnValue (X := X.tensor Z) (Y := Y.tensor W) H (a, a') (b, b') =
      drawnValue F a b * drawnValue G a' b' := by
  have hs : ∀ b, Differentiable ℝ (side b) := fun b =>
    (Block.contDiff_tube_const _).differentiable (by simp)
  refine (DefectTQFT.Network.value_of_isGlued (isGlued_tensor hH) F.isRegular_network
    G.isRegular_network (side_injective false).injOn (side_injective true).injOn
    (Diagram.coupons_network_eq_union (hs false) (side_injective false) (hs true)
      (side_injective true) hH (tube_ne G false) (tube_ne F true)) ?_
    (P₁ := fun c => (rowPoints X 0).map c = flat a ∧ (rowPoints Y 1).map c = flat b)
    (P₂ := fun c => (rowPoints Z 0).map c = flat a' ∧ (rowPoints W 1).map c = flat b')
    fun c _ => ?_).trans ?_
  · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, e⟩
    exact side_ne (F.plaque_mem_openCube c q hq).1.2 (G.plaque_mem_openCube c' q' hq').1.2 e.symm
  · rw [onPoints_comp_eqOn fun p hp => ((mem_rowPoints_zero_iff F).1 hp).1,
      onPoints_comp_eqOn fun p hp => ((mem_rowPoints_one_iff F).1 hp).1,
      onPoints_comp_eqOn fun p hp => ((mem_rowPoints_zero_iff G).1 hp).1,
      onPoints_comp_eqOn fun p hp => ((mem_rowPoints_one_iff G).1 hp).1]
    have h : ∀ {X : Row k} {t : ℝ} {f : ℝ × ℝ × ℝ → ℕ} {l l' : List ℕ} {a : Index X},
        (rowPoints X t).map f ++ l = flat a ++ l' ↔ (rowPoints X t).map f = flat a ∧ l = l' :=
      fun {X t f l l' a} => ⟨fun h => List.append_inj h (by
        rw [List.length_map, length_rowPoints, (forall₂_flat a).length_eq]),
          fun h => h.1 ▸ h.2 ▸ rfl⟩
    simp only [rowPoints_tensor, List.map_append, List.map_map]
    exact (and_congr h h).trans and_and_and_comm
  · rw [finsum_unique]
    refine congrArg₂ (· * ·) (congrArg _ (funext fun c => propext ?_))
      (congrArg _ (funext fun c => propext ?_))
    · exact and_iff_left (Subsingleton.elim _ _)
    · exact and_iff_left (Subsingleton.elim _ _)

end RibbonDiagramB.VectorSpaces

end
