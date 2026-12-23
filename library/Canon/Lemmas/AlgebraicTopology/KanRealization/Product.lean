/-
The realisation of the product with a standard simplex.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The realisation of a product with a standard simplex

A point of the product of two topological simplices is carried by exactly one chain in the grid
of pairs of vertices: the chain and its weights are determined by the two cumulative weight
functions, whose pointwise minimum is the cumulative weight function on the grid.

* `SSet.prodHomeomorph`: the realisation of `X ⊗ Δ[n]` is the product of the realisations, with
  the two projections as coordinates.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {X : SSet.{u}}

/-- A function on a finite partially ordered set is determined by its sums over initial segments
below single elements. -/
theorem eq_of_sum_le_eq {α : Type*} [PartialOrder α] [Fintype α] [DecidableRel (α := α) (· ≤ ·)]
    {f g : α → ℝ}
    (h : ∀ a, ∑ x ∈ Finset.univ.filter (· ≤ a), f x = ∑ x ∈ Finset.univ.filter (· ≤ a), g x) :
    f = g := by
  classical
  funext a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have ha : a ∈ Finset.univ.filter (· ≤ a) := Finset.mem_filter.2 ⟨Finset.mem_univ a, le_rfl⟩
    have := h a
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha,
      Finset.sum_congr rfl fun x hx => ih x (lt_of_le_of_ne
        (Finset.mem_filter.1 (Finset.mem_erase.1 hx).2).2 (Finset.mem_erase.1 hx).1)] at this
    exact add_right_cancel this

/-- The total weight pushed below an element. -/
theorem sum_le_map {ι α : Type*} [Fintype ι] [Fintype α] [Preorder α]
    [DecidableRel (α := α) (· ≤ ·)] (c : ι → α) (w : _root_.stdSimplex ℝ ι) (a : α) :
    ∑ x ∈ Finset.univ.filter (· ≤ a), _root_.stdSimplex.map c w x =
      ∑ j ∈ Finset.univ.filter (fun j => c j ≤ a), w j := by
  classical
  simp only [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (· ≤ a)) (g := c)
    (s := Finset.univ.filter fun j => c j ≤ a)
    (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩)]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.1 hx).2, h⟩, fun h => h.2⟩

/-- Along a chain of the grid, the weight below a pair is the smaller of the two weights below
its entries. -/
theorem sum_le_pair_eq_min {k p q : ℕ} (c : Fin (k + 1) → Fin (p + 1) × Fin (q + 1))
    (hc : Monotone c) (w : _root_.stdSimplex ℝ (Fin (k + 1))) (a : Fin (p + 1))
    (b : Fin (q + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j => c j ≤ (a, b)), w j =
      min (∑ j ∈ Finset.univ.filter (fun j => (c j).1 ≤ a), w j)
        (∑ j ∈ Finset.univ.filter (fun j => (c j).2 ≤ b), w j) := by
  by_cases h : ∀ j, (c j).1 ≤ a → (c j).2 ≤ b
  · have heq : Finset.univ.filter (fun j => c j ≤ (a, b)) =
        Finset.univ.filter (fun j => (c j).1 ≤ a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.le_def]
      exact ⟨fun hj => hj.1, fun hj => ⟨hj, h j hj⟩⟩
    rw [heq, min_eq_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j, h j (Finset.mem_filter.1 hj).2⟩)
      fun j _ _ => _root_.stdSimplex.zero_le w j
  · simp only [not_forall, not_le] at h
    obtain ⟨j₀, hj₁, hj₂⟩ := h
    have h' : ∀ j, (c j).2 ≤ b → (c j).1 ≤ a := fun j hj => by
      rcases le_total j j₀ with hle | hle
      · exact (hc hle).1.trans hj₁
      · exact absurd ((hc hle).2.trans hj) (not_le.2 hj₂)
    have heq : Finset.univ.filter (fun j => c j ≤ (a, b)) =
        Finset.univ.filter (fun j => (c j).2 ≤ b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.le_def]
      exact ⟨fun hj => hj.2, fun hj => ⟨h' j hj, hj⟩⟩
    rw [heq, min_eq_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j, h' j (Finset.mem_filter.1 hj).2⟩)
      fun j _ _ => _root_.stdSimplex.zero_le w j

/-- A strictly monotone chain of the grid with positive weights is determined by the two
pushforwards of its weights. -/
theorem chain_unique {k k' p q : ℕ} (c : Fin (k + 1) → Fin (p + 1) × Fin (q + 1))
    (c' : Fin (k' + 1) → Fin (p + 1) × Fin (q + 1)) (hc : StrictMono c) (hc' : StrictMono c')
    (w : _root_.stdSimplex ℝ (Fin (k + 1))) (w' : _root_.stdSimplex ℝ (Fin (k' + 1)))
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (h₁ : _root_.stdSimplex.map (fun j => (c j).1) w = _root_.stdSimplex.map (fun j => (c' j).1) w')
    (h₂ : _root_.stdSimplex.map (fun j => (c j).2) w =
      _root_.stdSimplex.map (fun j => (c' j).2) w') :
    ∃ hk : k = k', (hk ▸ c = c') ∧ (hk ▸ w = w') := by
  classical
  have hμ : (_root_.stdSimplex.map c w : Fin (p + 1) × Fin (q + 1) → ℝ) =
      _root_.stdSimplex.map c' w' := by
    refine eq_of_sum_le_eq fun a => ?_
    obtain ⟨a, b⟩ := a
    refine (sum_le_map c w (a, b)).trans (Eq.trans ?_ (sum_le_map c' w' (a, b)).symm)
    rw [sum_le_pair_eq_min c hc.monotone,
      sum_le_pair_eq_min c' hc'.monotone, ← sum_le_map (fun j => (c j).1),
      ← sum_le_map (fun j => (c j).2), h₁, h₂, sum_le_map, sum_le_map]
  have hpos : ∀ {m : ℕ} (d : Fin (m + 1) → Fin (p + 1) × Fin (q + 1))
      (v : _root_.stdSimplex ℝ (Fin (m + 1))), (∀ j, 0 < v j) →
      ∀ a, (0 < _root_.stdSimplex.map d v a ↔ a ∈ Set.range d) := by
    intro m d v hv a
    rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_pos_iff_of_nonneg fun j _ => _root_.stdSimplex.zero_le v j]
    exact ⟨fun ⟨j, hj, _⟩ => ⟨j, (Finset.mem_filter.1 hj).2⟩,
      fun ⟨j, hj⟩ => ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, hv j⟩⟩
  have hrange : Set.range c = Set.range c' := by
    ext a
    rw [← hpos c w hw, ← hpos c' w' hw', hμ]
  have hk : k = k' := by
    have h := congrArg Nat.card (congrArg Set.Elem hrange)
    rw [Nat.card_range_of_injective hc.injective, Nat.card_range_of_injective hc'.injective] at h
    simpa using h
  subst hk
  obtain rfl : c = c' := (hc.range_inj hc').1 hrange
  refine ⟨rfl, rfl, _root_.stdSimplex.ext (funext fun j => ?_)⟩
  have key : ∀ v : _root_.stdSimplex ℝ (Fin (k + 1)), _root_.stdSimplex.map c v (c j) = v j := by
    intro v
    rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_single j (fun a ha hne => ?_) (fun h => ?_)
    · exact absurd (hc.injective (Finset.mem_filter.1 ha).2) hne
    · exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).elim
  rw [← key w, ← key w', hμ]

/-- A monotone function on a finite linear order is turned into the map to the first index that
reaches a given value. -/
theorem exists_first_index {p : ℕ} (T : Fin (p + 1) → ℝ) (hT : Monotone T) (x : ℝ)
    (hx : x ≤ T (Fin.last p)) : ∃ g : Fin (p + 1), ∀ a, g ≤ a ↔ x ≤ T a := by
  classical
  have hne : (Finset.univ.filter fun a => x ≤ T a).Nonempty :=
    ⟨Fin.last p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  refine ⟨(Finset.univ.filter fun a => x ≤ T a).min' hne, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2.trans (hT ha)
  · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)

/-- Every pair of points of two simplices is carried by a chain of the grid. -/
theorem exists_chain {p q : ℕ} (t : _root_.stdSimplex ℝ (Fin (p + 1)))
    (s : _root_.stdSimplex ℝ (Fin (q + 1))) :
    ∃ (k : ℕ) (c : Fin (k + 1) →o Fin (p + 1) × Fin (q + 1))
      (w : _root_.stdSimplex ℝ (Fin (k + 1))),
      _root_.stdSimplex.map (fun j => (c j).1) w = t ∧
        _root_.stdSimplex.map (fun j => (c j).2) w = s := by
  classical
  let T : Fin (p + 1) → ℝ := fun a => ∑ x ∈ Finset.univ.filter (· ≤ a), t x
  let S : Fin (q + 1) → ℝ := fun b => ∑ x ∈ Finset.univ.filter (· ≤ b), s x
  have hmono : ∀ {r : ℕ} (v : _root_.stdSimplex ℝ (Fin (r + 1))),
      Monotone fun a => ∑ x ∈ Finset.univ.filter (· ≤ a), v x := fun v a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_filter.2
        ⟨Finset.mem_univ x, (Finset.mem_filter.1 hx).2.trans hab⟩)
      fun x _ _ => _root_.stdSimplex.zero_le v x
  have hlast : ∀ {r : ℕ} (v : _root_.stdSimplex ℝ (Fin (r + 1))),
      ∑ x ∈ Finset.univ.filter (· ≤ Fin.last r), v x = 1 := fun v => by
    rw [Finset.filter_true_of_mem fun x _ => Fin.le_last x, _root_.stdSimplex.sum_eq_one]
  have hnonneg : ∀ {r : ℕ} (v : _root_.stdSimplex ℝ (Fin (r + 1))) a,
      0 ≤ ∑ x ∈ Finset.univ.filter (· ≤ a), v x := fun v a =>
    Finset.sum_nonneg fun x _ => _root_.stdSimplex.zero_le v x
  let B : Finset ℝ := insert 0 (Finset.univ.image T ∪ Finset.univ.image S)
  obtain ⟨k, hk⟩ : ∃ k, B.card = k + 1 :=
    ⟨B.card - 1, by
      have h0 : 0 < B.card := (Finset.insert_nonempty (0 : ℝ) _ : B.Nonempty).card_pos
      omega⟩
  let W := B.orderEmbOfFin hk
  have hWrange : ∀ x ∈ B, ∃ i, W i = x := fun x hx => by
    have : x ∈ Set.range W := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hB : ∀ x ∈ B, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hnonneg t a, (hmono t (Fin.le_last a)).trans (hlast t).le⟩
    · exact ⟨hnonneg s a, (hmono s (Fin.le_last a)).trans (hlast s).le⟩
  have hW : ∀ j, 0 ≤ W j ∧ W j ≤ 1 := fun j => hB _ (Finset.orderEmbOfFin_mem B hk j)
  have hW0 : W 0 = 0 := by
    obtain ⟨i, hi⟩ := hWrange 0 (Finset.mem_insert_self _ _)
    exact le_antisymm (hi ▸ W.monotone (Fin.zero_le i)) (hW 0).1
  have hW1 : W (Fin.last k) = 1 := by
    obtain ⟨i, hi⟩ := hWrange (T (Fin.last p)) (by simp [B])
    refine le_antisymm (hW _).2 ?_
    have h := W.monotone (Fin.le_last i)
    rw [hi] at h
    exact (hlast t).ge.trans h
  let w : Fin (k + 1) → ℝ := Fin.cases (W 0) fun j => W j.succ - W j.castSucc
  have hsum : ∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j = W i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [show (Finset.univ.filter (· ≤ (0 : Fin (k + 1)))) = {0} by ext j; simp,
        Finset.sum_singleton]
      rfl
    | succ i ih =>
      have hins : Finset.univ.filter (· ≤ i.succ) =
          insert i.succ (Finset.univ.filter (· ≤ i.castSucc)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        simp only [Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hins, Finset.sum_insert (by simp), ih]
      simp [w]
  let ws : _root_.stdSimplex ℝ (Fin (k + 1)) :=
    ⟨w, Fin.cases (hW 0).1 (fun j => sub_nonneg.2 (W.monotone (Fin.castSucc_le_succ j))), by
      rw [← hW1, ← hsum, Finset.filter_true_of_mem fun j _ => Fin.le_last j]⟩
  choose g hg using fun j => exists_first_index T (hmono t) (W j)
    ((hW j).2.trans (hlast t).ge)
  choose g' hg' using fun j => exists_first_index S (hmono s) (W j)
    ((hW j).2.trans (hlast s).ge)
  refine ⟨k, ⟨fun j => (g j, g' j), fun i j hij =>
    ⟨(hg i _).2 ((W.monotone hij).trans ((hg j _).1 le_rfl)),
      (hg' i _).2 ((W.monotone hij).trans ((hg' j _).1 le_rfl))⟩⟩, ws, ?_, ?_⟩
  · refine _root_.stdSimplex.ext (eq_of_sum_le_eq fun a => ?_)
    rw [sum_le_map]
    obtain ⟨i, hi⟩ := hWrange (T a) (by simp [B])
    refine Eq.trans (Eq.trans ?_ (hsum i)) hi
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => W.le_iff_le.1 (((hg j a).1 h).trans hi.ge),
      fun h => (hg j a).2 ((W.monotone h).trans hi.le)⟩
  · refine _root_.stdSimplex.ext (eq_of_sum_le_eq fun b => ?_)
    rw [sum_le_map]
    obtain ⟨i, hi⟩ := hWrange (S b) (by simp [B])
    refine Eq.trans (Eq.trans ?_ (hsum i)) hi
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => W.le_iff_le.1 (((hg' j b).1 h).trans hi.ge),
      fun h => (hg' j b).2 ((W.monotone h).trans hi.le)⟩

/-- The characteristic map of a simplex of a standard simplex is an affine map. -/
theorem toTopHomeo_simplexMap {m n : ℕ} (τ : (Δ[n] : SSet.{u}) _⦋m⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) :
    SimplexCategory.toTopHomeo ⦋n⦌ (simplexMap τ t) =
      _root_.stdSimplex.map (stdSimplex.objEquiv τ) t := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective τ
  rw [Equiv.apply_symm_apply, simplexMap_apply,
    show yonedaEquiv.symm (stdSimplex.objEquiv.symm f : (Δ[n] : SSet.{u}) _⦋m⦌) =
      SSet.stdSimplex.map f from yonedaEquiv.injective (by simp [yonedaEquiv_map]),
    SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]

/-- The two coordinates of a point of the realisation of a product with a standard simplex. -/
def prodCoords (X : SSet.{u}) (n : ℕ) (z : SSet.toTop.obj (X ⊗ Δ[n])) :
    SSet.toTop.obj X × _root_.stdSimplex ℝ (Fin (n + 1)) :=
  (SSet.toTop.map (fst X Δ[n]) z,
    SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTop.map (snd X Δ[n]) z))

/-- The coordinates are continuous. -/
theorem continuous_prodCoords (X : SSet.{u}) (n : ℕ) : Continuous (prodCoords X n) :=
  (SSet.toTop.map (fst X Δ[n])).hom.continuous.prodMk
    ((SimplexCategory.toTopHomeo ⦋n⦌).continuous.comp
      (SSet.toTop.map (snd X Δ[n])).hom.continuous)

/-- The coordinates of a point of a simplex of the product. -/
theorem prodCoords_simplexMap {n k : ℕ} (z : (X ⊗ Δ[n] : SSet.{u}) _⦋k⦌)
    (t : _root_.stdSimplex ℝ (Fin (k + 1))) :
    prodCoords X n (simplexMap z t) =
      (simplexMap z.1 t, _root_.stdSimplex.map (stdSimplex.objEquiv z.2) t) := by
  rw [prodCoords, toTop_map_simplexMap, toTop_map_simplexMap, toTopHomeo_simplexMap]
  rfl

/-- The coordinates of a point of the product of two standard simplices. -/
theorem prodCoords_stdSimplex {m n k : ℕ} (z : (Δ[m] ⊗ Δ[n] : SSet.{u}) _⦋k⦌)
    (t : _root_.stdSimplex ℝ (Fin (k + 1))) :
    (SimplexCategory.toTopHomeo ⦋m⦌ (prodCoords Δ[m] n (simplexMap z t)).1,
        (prodCoords Δ[m] n (simplexMap z t)).2) =
      (_root_.stdSimplex.map (fun j => (prodStdSimplex.objEquiv z j).1) t,
        _root_.stdSimplex.map (fun j => (prodStdSimplex.objEquiv z j).2) t) := by
  rw [prodCoords_simplexMap, toTopHomeo_simplexMap]
  rfl

/-- For two standard simplices the coordinates are bijective. -/
theorem bijective_prodCoords_stdSimplex (m n : ℕ) :
    Function.Bijective (prodCoords (Δ[m] : SSet.{u}) n) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨y, t, ht, hya⟩ := exists_cell a
    obtain ⟨y', s, hs, hyb⟩ := exists_cell b
    generalize cellDim a = k at y t ht hya
    generalize cellDim b = k' at y' s hs hyb
    subst hya hyb
    have h := congrArg (fun r => (SimplexCategory.toTopHomeo ⦋m⦌ r.1, r.2)) hab
    simp only at h
    rw [prodCoords_stdSimplex, prodCoords_stdSimplex, Prod.mk.injEq] at h
    obtain ⟨hk, hc, hw⟩ := chain_unique _ _
      ((prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv y.1).1 y.2)
      ((prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv y'.1).1 y'.2) t s ht hs h.1 h.2
    subst hk
    subst hw
    obtain rfl : y = y' :=
      Subtype.ext (prodStdSimplex.objEquiv.injective (OrderHom.ext _ _ hc))
    rfl
  · obtain ⟨k, c, w, h₁, h₂⟩ := exists_chain (SimplexCategory.toTopHomeo ⦋m⦌ x.1) x.2
    refine ⟨simplexMap (prodStdSimplex.objEquiv.symm c) w, ?_⟩
    have h := prodCoords_stdSimplex (prodStdSimplex.objEquiv.symm c) w
    rw [Equiv.apply_symm_apply, h₁, h₂, Prod.mk.injEq] at h
    exact Prod.ext ((SimplexCategory.toTopHomeo ⦋m⦌).injective h.1) h.2

/-- The realisation of a product of standard simplices is compact. -/
theorem compactSpace_toTop_prod_stdSimplex (m n : ℕ) :
    CompactSpace (SSet.toTop.obj (Δ[m] ⊗ Δ[n] : SSet.{u})) := by
  refine ⟨?_⟩
  have : Set.univ = ⋃ p : Σ k : ℕ, (Δ[m] ⊗ Δ[n] : SSet.{u}).nonDegenerate k,
      Set.range (simplexMap p.2.1) := by
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    obtain ⟨y, t, -, hy⟩ := exists_cell x
    exact Set.mem_iUnion.2 ⟨⟨_, y⟩, t, hy⟩
  rw [this]
  have : Finite (Σ k : ℕ, (Δ[m] ⊗ Δ[n] : SSet.{u}).nonDegenerate k) :=
    Finite.of_equiv (Δ[m] ⊗ Δ[n] : SSet.{u}).N
      { toFun := fun x => ⟨x.dim, x.simplex, x.nonDegenerate⟩
        invFun := fun p => N.mk p.2.1 p.2.2
        left_inv := fun x => rfl
        right_inv := fun p => rfl }
  exact isCompact_iUnion fun p => isCompact_range (simplexMap p.2.1).continuous

/-- The homeomorphism for two standard simplices. -/
def prodStdHomeomorph (m n : ℕ) : SSet.toTop.obj (Δ[m] ⊗ Δ[n] : SSet.{u}) ≃ₜ
    _root_.stdSimplex ℝ (Fin (m + 1)) × _root_.stdSimplex ℝ (Fin (n + 1)) :=
  have := compactSpace_toTop_prod_stdSimplex.{u} m n
  Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.ofBijective _ (bijective_prodCoords_stdSimplex m n)).trans
      (Equiv.prodCongr (SimplexCategory.toTopHomeo ⦋m⦌).toEquiv (Equiv.refl _)))
    (((SimplexCategory.toTopHomeo ⦋m⦌).continuous.prodMap continuous_id).comp
      (continuous_prodCoords _ n))

/-- The homeomorphisms for standard simplices are natural. -/
theorem prodStdHomeomorph_symm_map {m k n : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) (s : _root_.stdSimplex ℝ (Fin (n + 1))) :
    (prodStdHomeomorph.{u} k n).symm (_root_.stdSimplex.map f t, s) =
      SSet.toTop.map (SSet.stdSimplex.map f ▷ Δ[n]) ((prodStdHomeomorph m n).symm (t, s)) := by
  rw [Homeomorph.symm_apply_eq]
  have h : prodStdHomeomorph.{u} m n ((prodStdHomeomorph m n).symm (t, s)) = (t, s) :=
    Homeomorph.apply_symm_apply _ _
  generalize (prodStdHomeomorph m n).symm (t, s) = z at h ⊢
  obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ h
  refine Prod.ext ?_ ?_
  · change _ = SimplexCategory.toTopHomeo ⦋k⦌ (SSet.toTop.map (fst _ _) (SSet.toTop.map _ z))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_fst, Functor.map_comp,
      ConcreteCategory.comp_apply, SimplexCategory.toTopHomeo_naturality_apply, ← h₁]
    rfl
  · change _ = SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTop.map (snd _ _) (SSet.toTop.map _ z))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_snd, ← h₂]
    rfl

/-- The family that gives the inverse of the coordinates. -/
def prodLift (n : ℕ) {m : ℕ} (σ : X _⦋m⦌) :
    C(_root_.stdSimplex ℝ (Fin (m + 1)),
      C(_root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj (X ⊗ Δ[n]))) :=
  ContinuousMap.curry ⟨fun p =>
      SSet.toTop.map (yonedaEquiv.symm σ ▷ Δ[n]) ((prodStdHomeomorph m n).symm p),
    (SSet.toTop.map (yonedaEquiv.symm σ ▷ Δ[n])).hom.continuous.comp
      (prodStdHomeomorph m n).symm.continuous⟩

/-- The family is compatible with the identifications of the realisation. -/
theorem prodLift_map (n : ℕ) {m k : ℕ} (f : ⦋m⦌ ⟶ ⦋k⦌) (σ : X _⦋k⦌)
    (t : _root_.stdSimplex ℝ (Fin (m + 1))) :
    prodLift n (X.map f.op σ) t = prodLift n σ (_root_.stdSimplex.map f t) := by
  refine ContinuousMap.ext fun s => ?_
  change SSet.toTop.map (yonedaEquiv.symm (X.map f.op σ) ▷ Δ[n])
      ((prodStdHomeomorph m n).symm (t, s)) =
    SSet.toTop.map (yonedaEquiv.symm σ ▷ Δ[n])
      ((prodStdHomeomorph k n).symm (_root_.stdSimplex.map f t, s))
  rw [prodStdHomeomorph_symm_map, ← yonedaEquiv_symm_naturality_left, comp_whiskerRight,
    Functor.map_comp, ConcreteCategory.comp_apply]

/-- The coordinates of the realisation of a product with a standard simplex are bijective, and
the inverse is continuous. -/
theorem exists_prodCoords_inverse (X : SSet.{u}) (n : ℕ) :
    ∃ R : C(SSet.toTop.obj X × _root_.stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj (X ⊗ Δ[n])),
      (∀ z, R (prodCoords X n z) = z) ∧ ∀ x, prodCoords X n (R x) = x := by
  obtain ⟨G, hG, -⟩ := existsUnique_desc (X := X) (fun m σ => prodLift n σ.1)
    fun a b c σ f e τ h t => by rw [← prodLift_map, h, prodLift_map]
  have hG' : ∀ {m : ℕ} (σ : X _⦋m⦌) (t), G (simplexMap σ t) = prodLift n σ t := by
    intro m σ t
    obtain ⟨d, e, -, y, hy⟩ := X.exists_nonDegenerate σ
    rw [hy, simplexMap_map, hG, prodLift_map]
  refine ⟨ContinuousMap.uncurry G, fun z => ?_, fun x => ?_⟩
  · obtain ⟨k, y, t, rfl⟩ := exists_simplexMap_eq z
    rw [prodCoords_simplexMap]
    change G (simplexMap y.1 t) (_root_.stdSimplex.map (stdSimplex.objEquiv y.2) t) = _
    rw [hG']
    change SSet.toTop.map (yonedaEquiv.symm y.1 ▷ Δ[n]) ((prodStdHomeomorph k n).symm
      (t, _root_.stdSimplex.map (stdSimplex.objEquiv y.2) t)) = _
    let d : (Δ[k] ⊗ Δ[n] : SSet.{u}) _⦋k⦌ := (yonedaEquiv (𝟙 Δ[k]), y.2)
    have hd : (prodStdHomeomorph k n).symm (t, _root_.stdSimplex.map (stdSimplex.objEquiv y.2) t) =
        simplexMap d t := by
      rw [Homeomorph.symm_apply_eq]
      refine Eq.trans ?_ (prodCoords_stdSimplex d t).symm
      refine Prod.ext ?_ rfl
      exact ((congrArg (fun f : ⦋k⦌ ⟶ ⦋k⦌ => _root_.stdSimplex.map f t)
        (show stdSimplex.objEquiv (yonedaEquiv (𝟙 (Δ[k] : SSet.{u}))) = 𝟙 ⦋k⦌ by simp)).trans
          (_root_.stdSimplex.map_id_apply t)).symm
    rw [hd, toTop_map_simplexMap]
    refine congrArg (fun r => simplexMap r t) (Prod.ext ?_ rfl)
    exact (yonedaEquiv_comp (𝟙 Δ[k]) (yonedaEquiv.symm y.1)).symm.trans (by simp)
  · obtain ⟨x, s⟩ := x
    obtain ⟨m, σ, t, rfl⟩ := exists_simplexMap_eq x
    change prodCoords X n (G (simplexMap σ t) s) = _
    rw [hG']
    change prodCoords X n (SSet.toTop.map (yonedaEquiv.symm σ ▷ Δ[n])
      ((prodStdHomeomorph m n).symm (t, s))) = _
    have h : prodStdHomeomorph.{u} m n ((prodStdHomeomorph m n).symm (t, s)) = (t, s) :=
      Homeomorph.apply_symm_apply _ _
    generalize (prodStdHomeomorph m n).symm (t, s) = z at h ⊢
    obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ h
    refine Prod.ext ?_ ?_
    · change SSet.toTop.map (fst _ _) (SSet.toTop.map _ z) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_fst, Functor.map_comp,
        ConcreteCategory.comp_apply, simplexMap_apply, ← h₁]
      exact congrArg _ ((SimplexCategory.toTopHomeo ⦋m⦌).symm_apply_apply _).symm
    · change SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTop.map (snd _ _) (SSet.toTop.map _ z)) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_snd]
      exact h₂

/-- The realisation of the product with a standard simplex is the product of the realisations. -/
def prodHomeomorph (X : SSet.{u}) (n : ℕ) :
    SSet.toTop.obj (X ⊗ Δ[n]) ≃ₜ SSet.toTop.obj X × SSet.toTop.obj (Δ[n] : SSet.{u}) :=
  Homeomorph.trans
    { toFun := prodCoords X n
      invFun := (exists_prodCoords_inverse X n).choose
      left_inv := (exists_prodCoords_inverse X n).choose_spec.1
      right_inv := (exists_prodCoords_inverse X n).choose_spec.2
      continuous_toFun := continuous_prodCoords X n
      continuous_invFun := (exists_prodCoords_inverse X n).choose.continuous }
    ((Homeomorph.refl _).prodCongr (SimplexCategory.toTopHomeo ⦋n⦌).symm)

/-- The coordinates of the homeomorphism are the two projections. -/
theorem prodHomeomorph_apply (X : SSet.{u}) (n : ℕ) (z : SSet.toTop.obj (X ⊗ Δ[n])) :
    prodHomeomorph X n z = (SSet.toTop.map (fst X Δ[n]) z, SSet.toTop.map (snd X Δ[n]) z) :=
  Prod.ext rfl ((SimplexCategory.toTopHomeo ⦋n⦌).symm_apply_apply _)

end SSet
