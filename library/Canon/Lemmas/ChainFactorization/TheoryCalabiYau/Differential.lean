/-
The differential of the action of a disc.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.SplitSum
import Canon.Lemmas.ChainFactorization.ClosedSector.AnnulusBoundary
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.SplitJoin

/-!
# The differential of the action of a disc

The boundary of the disc of an operation is the sum of the joins of two smaller discs, so an
operation of an open theory satisfies the Stasheff relation; units, pairings and copairings are
chain maps up to sign.

* `d_discCell_mult`: the boundary of the disc of an operation.
* `d_act`: the law of the extended category.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory CellList

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- Before a closed morphism of degree zero the differential passes on. -/
theorem d_comp_closed {X Y Z : Open K d L} (f : X ⟶ Y) {g : Y ⟶ Z}
    (hg : closedDegZero (Open K d L) g) :
    ChainDGCategory.d X Z (f ≫ g) = ChainDGCategory.d X Y f ≫ g := by
  rw [ChainDGCategory.d_comp f hg.1, hg.2, Limits.comp_zero, zero_add, Int.negOnePow_zero,
    one_smul]

/-- After a closed morphism of degree zero the differential passes on. -/
theorem d_closed_comp {X Y Z : Open K d L} {f : X ⟶ Y} (hf : closedDegZero (Open K d L) f)
    {q : ℤ} {g : Y ⟶ Z} (hg : g ∈ homDeg Y Z q) :
    ChainDGCategory.d X Z (f ≫ g) = f ≫ ChainDGCategory.d Y Z g := by
  rw [ChainDGCategory.d_comp f hg, hf.2, Limits.zero_comp, smul_zero, add_zero]

/-- The differential of a disc beside intervals is that of the disc, beside them. -/
theorem d_discHom (g : Disc L) (α : List (L × L)) :
    ChainDGCategory.d _ _ (discHom g α :
        (openObject (α ++ g.source) : Open K d L) ⟶ openObject (α ++ g.target)) =
      appendInv α g.source ≫
        tensorHom (𝟙 (openObject α : Open K d L)) (ChainDGCategory.d _ _ (discCell g)) ≫
          appendHom α g.target := by
  have e : (discHom g α : (openObject (α ++ g.source) : Open K d L) ⟶ _) =
      appendInv α g.source ≫ tensorHom (𝟙 (openObject α : Open K d L)) (discCell g) ≫
        appendHom α g.target := by
    rw [← appendHom_discHom, ← Category.assoc, appendInv_appendHom, Category.id_comp]
  have h₁ : closedDegZero (Open K d L) (𝟙 (openObject α : Open K d L)) :=
    relabelHom_refl (openObject α : Open K d L) ▸ closedDegZero_relabelHom _
  rw [e, d_closed_comp (f := appendInv α g.source) (closedDegZero_relabelHom _)
      (ChainDGCategory.comp_mem (tensorHom_mem (id_mem _) (discCell_mem g))
        (closedDegZero_appendHom _ _).1),
    d_comp_closed _ (closedDegZero_appendHom _ _), d_tensorHom _ (id_mem _), h₁.2, map_zero,
    LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul]

/-- The value at intervals of a disc without four slots is closed. -/
theorem d_discCell_small (g : Disc L) (hg : g.branes.length ≤ 3) :
    ChainDGCategory.d _ _ (discCell g : (openObject g.source : Open K d L) ⟶ _) = 0 := by
  refine InducedCategory.hom_ext ?_
  show boundaryChain K d _ _ (chainClass K d g.cell) = 0
  rw [boundaryChain_chainClass g.isNodal_cell, boundarySum, boundaryTerms]
  have hnil : ∀ (l : CellList (openBoundary g.source) (openBoundary g.target)),
      (∀ x ∈ l, x.splitTerms d = []) → splitList d l = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [splitList, hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
      rfl
  rw [hnil _ fun x hx => ?_, signedSum_nil]
  simp only [Disc.cell, List.mem_map, List.mem_append, List.mem_cons] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rcases hy with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · refine List.filterMap_eq_nil_iff.2 fun t ht => if_neg ?_
    obtain ⟨i, hi, j, hj, rfl⟩ : ∃ i, i < g.branes.length + 1 ∧
        ∃ j, j < g.branes.length + 1 - i ∧
        t = ((g.branes.zipIdx.map fun p => ((p.2 + 2, some p.1) : ℕ × Option L)).take i,
          ((g.branes.zipIdx.map fun p => ((p.2 + 2, some p.1) : ℕ × Option L)).drop i).take j,
          (g.branes.zipIdx.map fun p => ((p.2 + 2, some p.1) : ℕ × Option L)).drop (i + j)) := by
      simpa [cuts, List.mem_flatMap, Function.comp_def, Prod.map, eq_comm] using ht
    rintro ⟨h₁, h₂, h₃⟩
    simp at h₁ h₂ h₃
    omega
  all_goals rfl

/-- The sign with which the disc of an operation acts. -/
theorem weight_mult (M : List L) (hM : 3 ≤ M.length) :
    (Disc.mult M hM).weight = (((M.length : ℤ) - 1).negOnePow : ℤ) := by
  simp [Disc.weight, Nat.cast_sub (show 1 ≤ M.length by omega)]

/-- A sign of the degenerations: that of the relation. -/
def relationSign (K : Type u) [Field K] [CharZero K] (n r s : ℕ) : K :=
  (((r : ℤ) + s * ((n : ℤ) - 1 - r - s)).negOnePow : ℤ)

/-- The cell of the disc of an operation, between the sequences of the path. -/
def pathCell (M : List L) (hM : M ≠ []) :
    CellList (openBoundary (arcs M)) (openBoundary [span M hM]) :=
  CellItem.disc ((M.rotate 1).zipIdx.map fun p => (p.2, some p.1)) ::
    CellItem.openOut ⟨0, Nat.one_pos⟩ (arcs M).length ::
      (List.finRange (openBoundary (arcs M)).numOpen).map fun k => CellItem.openIn k k.val

/-- **The boundary of the disc of an operation.** -/
theorem boundarySum_pathCell (M : List L) (hM : 3 ≤ M.length) :
    boundarySum K d (pathCell M (List.ne_nil_of_length_pos (by omega))) =
      ∑ r ∈ Finset.range M.length, ∑ s ∈ Finset.range M.length,
        if h : r + s < M.length ∧ 2 ≤ s ∧ s + 2 ≤ M.length then
          relationSign K M.length r s •
            ((relationHom M (List.ne_nil_of_length_pos (by omega)) r s h.1 h.2.1 h.2.2 :
              (openObject (arcs M) : Open K d L) ⟶ _).hom :
                SurfaceChains K d (openBoundary (arcs M))
                (openBoundary [span M (List.ne_nil_of_length_pos (by omega))]))
        else 0 := by
  have hne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [boundarySum, boundaryTerms]
  have hcell : (pathCell M hne).map (CellItem.mapSlots (· + 2)) =
      CellItem.disc (shiftedWord M) ::
      CellItem.openOut ⟨0, Nat.one_pos⟩ ((arcs M).length + 2) ::
        (List.finRange (openBoundary (arcs M)).numOpen).map fun k =>
          CellItem.openIn k (k.val + 2) := by
    simp [pathCell, CellItem.mapSlots, shiftedWord, Prod.map]
  rw [hcell]
  set J : CellList (openBoundary (arcs M)) (openBoundary [span M hne]) :=
    CellItem.openOut ⟨0, Nat.one_pos⟩ ((arcs M).length + 2) ::
      (List.finRange (openBoundary (arcs M)).numOpen).map fun k => CellItem.openIn k (k.val + 2)
    with hJ
  have hJ₀ : splitList d J = [] := by
    have : ∀ (l : List (Fin (openBoundary (arcs M)).numOpen)),
        splitList d (l.map fun k => CellItem.openIn k (k.val + 2) :
          CellList (openBoundary (arcs M)) (openBoundary [span M hne])) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih => simp [splitList, CellItem.splitTerms, ih]
    simp [hJ, splitList, CellItem.splitTerms, this]
  rw [splitList, hJ₀, List.map_nil, List.append_nil, CellItem.splitTerms, List.map_filterMap]
  rw [List.filterMap_congr (g := fun x : List (ℕ × Option L) × List (ℕ × Option L) ×
      List (ℕ × Option L) =>
        if x.1 ≠ [] ∧ 2 ≤ x.2.1.length ∧ 2 ≤ x.1.length + x.2.2.length then
        some ((x.1.length : ℤ) + x.2.1.length * (x.2.2.length + 1) + d * x.2.1.length,
          [CellItem.disc (CellItem.splitWord x.1 x.2.1 x.2.2).1,
            CellItem.disc (CellItem.splitWord x.1 x.2.1 x.2.2).2, CellItem.edge 0 1] ++ J)
      else none) (fun x _ => by split_ifs <;> simp_all)]
  rw [signedSum_filterMap_cuts (K := K) (chainClass K d) (fun P B R =>
      P ≠ [] ∧ 2 ≤ B.length ∧ 2 ≤ P.length + R.length) (fun P B R =>
      ((P.length : ℤ) + B.length * (R.length + 1) + d * B.length,
        [CellItem.disc (CellItem.splitWord P B R).1,
          CellItem.disc (CellItem.splitWord P B R).2, CellItem.edge 0 1] ++ J)),
    ClosedSector.cutSum_eq_sum, ← Finset.sum_filter, ← Finset.sum_product']
  rw [length_shiftedWord]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ =>
    x.1 + x.2 < M.length ∧ 2 ≤ x.2 ∧ x.2 + 2 ≤ M.length) fun x _ hx => by
      by_contra h
      exact hx (dif_neg h)]
  refine Finset.sum_nbij' (fun x => (cutAt x.1 x.2, cutLength M.length x.1 x.2))
    (fun p => if p.1 + p.2 = M.length then (0, p.1) else p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, cutAt, cutLength,
      List.length_take, List.length_drop, length_shiftedWord, ne_eq, List.take_eq_nil_iff] at hx ⊢
    obtain ⟨-, h₁, h₂, h₃⟩ := hx
    rcases eq_or_ne r 0 with rfl | hr
    · refine ⟨⟨⟨by simp; omega, by simp⟩, by simp; omega⟩, ?_, by simp; omega,
        by simp; omega⟩
      rintro (h | h)
      · simp at h; omega
      · rw [← List.length_eq_zero_iff, length_shiftedWord] at h; omega
    · simp only [if_neg hr]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_, by omega, by omega⟩
      rintro (h | h)
      · omega
      · rw [← List.length_eq_zero_iff, length_shiftedWord] at h; omega
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_take,
      List.length_drop, length_shiftedWord, ne_eq, List.take_eq_nil_iff] at hx ⊢
    obtain ⟨⟨⟨hi, hj⟩, hij⟩, h₁, h₂, h₃⟩ := hx
    have hi0 : i ≠ 0 := fun h => h₁ (Or.inl h)
    split_ifs <;> simp <;> omega
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_filter, cutAt, cutLength] at hx ⊢
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [if_true]
      rw [if_pos (show s + (M.length - s) = M.length by omega)]
    · simp only [if_neg hr]
      rw [if_neg (show r + s ≠ M.length by omega)]
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.length_take,
      List.length_drop, length_shiftedWord, ne_eq, List.take_eq_nil_iff] at hx
    obtain ⟨⟨⟨hi, hj⟩, hij⟩, h₁, h₂, h₃⟩ := hx
    have hi0 : i ≠ 0 := fun h => h₁ (Or.inl h)
    simp only [cutAt, cutLength]
    split_ifs <;> simp <;> omega
  · rintro ⟨r, s⟩ hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨-, h⟩ := hx
    refine (dif_pos h).trans ?_
    have key := relationHom_hom (K := K) (d := d) M hM r s h.1 h.2.1 h.2.2
    refine Eq.trans ?_ (Eq.trans key.symm ?_)
    · rfl
    have hlen : ∀ i j : ℕ, i + j ≤ M.length → ((shiftedWord M).take i).length = i ∧
        (((shiftedWord M).drop i).take j).length = j ∧
          ((shiftedWord M).drop (i + j)).length = M.length - (i + j) := fun i j hij => by
      simp [length_shiftedWord]; omega
    obtain ⟨e₁, e₂, e₃⟩ := hlen (cutAt r s) (cutLength M.length r s) (by
      simp only [cutAt, cutLength]; split_ifs <;> omega)
    dsimp only
    rw [e₁, e₂, e₃]
    rfl

/-- The differential of the disc of an operation. -/
theorem d_discCell_mult (M : List L) (hM : 3 ≤ M.length) :
    ChainDGCategory.d (openObject (arcs M) : Open K d L)
        (openObject [span M (List.ne_nil_of_length_pos (by omega))]) (discCell (.mult M hM)) =
      ∑ r ∈ Finset.range M.length, ∑ s ∈ Finset.range M.length,
        if h : r + s < M.length ∧ 2 ≤ s ∧ s + 2 ≤ M.length then
          relationSign K M.length r s •
            (relationHom M (List.ne_nil_of_length_pos (by omega)) r s h.1 h.2.1 h.2.2 :
              (openObject (arcs M) : Open K d L) ⟶ _)
        else 0 := by
  let val : ((openObject (arcs M) : Open K d L) ⟶
      openObject [span M (List.ne_nil_of_length_pos (by omega))]) →+
      SurfaceChains K d (openBoundary (arcs M))
        (openBoundary [span M (List.ne_nil_of_length_pos (by omega))]) :=
    { toFun := fun f => f.hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine InducedCategory.hom_ext (((boundaryChain_chainClass
    (Disc.mult M hM).isNodal_cell).trans
    (boundarySum_pathCell M hM)).trans ?_)
  refine (((map_sum val _ _).trans (Finset.sum_congr rfl fun r _ =>
    (map_sum val _ _).trans (Finset.sum_congr rfl fun s _ =>
      (apply_dite val _ _ _).trans rfl))).symm)

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- Equal sequences may be exchanged through a tensor product. -/
theorem tensorBeside_ofEq {α β β' γ γ' : List (L × L)} (e₁ : β = β') (e₂ : γ = γ')
    (f : (openObject β' : Open K d L) ⟶ openObject γ) :
    appendInv α β ≫ tensorHom (𝟙 (openObject α : Open K d L))
        (permHom (IntervalPerm.ofEq e₁) ≫ f ≫ permHom (IntervalPerm.ofEq e₂)) ≫
          appendHom α γ' =
      permHom (IntervalPerm.ofEq (congrArg (α ++ ·) e₁)) ≫
        (appendInv α β' ≫ tensorHom (𝟙 (openObject α : Open K d L)) f ≫
          appendHom α γ) ≫
          permHom (IntervalPerm.ofEq (congrArg (α ++ ·) e₂)) := by
  subst e₁ e₂
  have h : ∀ {δ : List (L × L)} (p : δ = δ),
      (permHom (IntervalPerm.ofEq p) : (openObject δ : Open K d L) ⟶ _) = 𝟙 _ := fun p => by
    rw [show IntervalPerm.ofEq p = IntervalPerm.refl _ from IntervalPerm.ext_pos fun _ => rfl,
      permHom_refl]
  simp only [h, Category.id_comp, Category.comp_id]

/-- A join between equal sequences, beside intervals. -/
theorem beside_joinHom (g h : Disc L) (α P R : List (L × L))
    (hh : (P ++ g.target) ++ R = h.source) {β γ : List (L × L)} (eA : β = (P ++ g.source) ++ R)
    (eC : h.target = γ) (eA' : α ++ β = ((α ++ P) ++ g.source) ++ R)
    (eC' : α ++ h.target = α ++ γ) :
    appendInv α β ≫ tensorHom (𝟙 (openObject α : Open K d L))
        (permHom (IntervalPerm.ofEq eA) ≫ joinHom g h P R hh ≫
          permHom (IntervalPerm.ofEq eC)) ≫
          appendHom α γ =
      permHom (IntervalPerm.ofEq eA') ≫ joinBeside g h α P R hh ≫
        permHom (IntervalPerm.ofEq eC') := by
  rw [tensorBeside_ofEq, joinBeside_eq]
  simp only [Category.assoc, permHom_comp_assoc]
  rfl

/-- A disc feeding another one beside intervals, as the action of one morphism. -/
theorem permMap_discMap_actBetween (hM : IsHSplit M) (g h : Disc L) (α P R : List (L × L))
    (hh : (P ++ g.target) ++ R = h.source) {β γ : List (L × L)}
    (eA : β = ((α ++ P) ++ g.source) ++ R) (eB : ((α ++ P) ++ g.target) ++ R = α ++ h.source)
    (eC : α ++ h.target = γ) (x : M.obj (openObject β)) :
    permMap M (IntervalPerm.ofEq eC) (discMap M h α (permMap M (IntervalPerm.ofEq eB)
        ((intervalFunctor M hM).actBetween (discMap M) g (α ++ P) R
          (permMap M (IntervalPerm.ofEq eA) x)))) =
      ((h.weight * g.weight : ℤ) : K) • M.act (permHom (IntervalPerm.ofEq eA) ≫
        joinBeside g h α P R hh ≫ permHom (IntervalPerm.ofEq eC)) x := by
  rw [actBetween_apply, discMap_apply]
  simp only [map_smul, smul_smul, ← M.act_comp, Category.assoc, joinBeside, Int.cast_mul]

/-- A term of the relation is a join beside intervals. -/
theorem relationTerm_apply (hM : IsHSplit M) (P : List L) (hP : 2 ≤ P.length) (r s : ℕ)
    (h : r + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) (α : List (L × L))
    (x : M.obj (openObject (α ++ arcs P))) :
    (intervalFunctor M hM).relationTerm (discMap M) P hP r s h hs hs' α x =
      (((P.length : ℤ)).negOnePow : ℤ) • M.act (appendInv α (arcs P) ≫
        tensorHom (𝟙 (openObject α : Open K d L))
          (relationHom P (List.ne_nil_of_length_pos (by omega)) r s h hs hs') ≫
        appendHom α [span P (List.ne_nil_of_length_pos (by omega))]) x := by
  have hw : (Disc.mult (outer P r s) (length_outer P r s h hs')).weight *
      (Disc.mult (block P r s) (length_block P r s h hs)).weight =
        (((P.length : ℤ)).negOnePow : ℤ) := by
    rw [weight_mult, weight_mult, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg Units.val (Int.negOnePow_eq_iff _ _ |>.2 ⟨0, ?_⟩)
    rw [outer, block, List.length_append, List.length_take, List.length_take, List.length_drop,
      List.length_drop, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    push_cast [Nat.cast_sub (show r + s ≤ P.length by omega)]
    ring
  refine (permMap_discMap_actBetween M hM (.mult (block P r s) (length_block P r s h hs))
    (.mult (outer P r s) (length_outer P r s h hs')) α (arcs (P.take (r + 1)))
    (arcs (P.drop (r + s))) (arcs_outer P r s h) _ _ _ x).trans ?_
  rw [hw, ← Int.cast_smul_eq_zsmul K, relationHom]
  exact congrArg (fun φ => ((((P.length : ℤ)).negOnePow : ℤ) : K) • M.act φ x)
    (beside_joinHom (.mult (block P r s) (length_block P r s h hs))
      (.mult (outer P r s) (length_outer P r s h hs')) α (arcs (P.take (r + 1)))
      (arcs (P.drop (r + s))) (arcs_outer P r s h) _ _ _ _).symm

/-- **The differential of a disc beside intervals.** -/
theorem d_act (hM : IsHSplit M) (g : Disc L) (α : List (L × L))
    (x : M.obj (openObject (α ++ g.source))) :
    M.d _ (discMap M g α x) = (g.deg d).negOnePow • discMap M g α (M.d _ x) +
      (intervalFunctor M hM).discBoundary (discMap M) g α x := by
  rw [discMap_apply, discMap_apply, map_smul, M.d_act x (discHom_mem g α), smul_add, add_comm,
    smul_comm (g.weight : K)]
  refine congrArg _ ?_
  rw [d_discHom]
  cases g with
  | mult P hP =>
    change M.obj (openObject (α ++ arcs P)) at x
    show _ = -((intervalFunctor M hM).relationSum (discMap M) P (by omega) α x)
    have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    let Ψ : ((openObject (arcs P) : Open K d L) ⟶ openObject [span P hne]) →ₗ[K]
        M.obj (openObject (α ++ [span P hne])) :=
      { toFun := fun f => M.act (appendInv α (arcs P) ≫
          tensorHom (𝟙 (openObject α : Open K d L)) f ≫ appendHom α [span P hne]) x
        map_add' := fun f f' => by simp
        map_smul' := fun c f => by simp }
    show ((Disc.mult P hP).weight : K) • Ψ (ChainDGCategory.d (openObject (arcs P) : Open K d L)
      (openObject [span P hne]) (discCell (.mult P hP))) = _
    rw [d_discCell_mult]
    simp only [map_sum, IntervalFunctor.relationSum, LinearMap.coe_sum, Finset.sum_apply,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rw [map_smul, LinearMap.smul_apply, relationTerm_apply, relationSign, weight_mult]
      show _ • _ • Ψ _ = -(_ • _ • Ψ _)
      rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul,
        ← neg_smul]
      refine congrArg (· • _) ?_
      rw [Int.negOnePow_sub, Int.negOnePow_one]
      push_cast
      ring
    · simp
  | unit a =>
    simp [d_discCell_small (Disc.unit a) (by simp [Disc.branes]), IntervalFunctor.discBoundary]
  | pairing a b =>
    simp [d_discCell_small (Disc.pairing a b) (by simp [Disc.branes]), IntervalFunctor.discBoundary]
  | copairing a b =>
    simp [d_discCell_small (Disc.copairing a b) (by simp [Disc.branes]),
      IntervalFunctor.discBoundary]

end ChainFactorization.TheoryCalabiYau
