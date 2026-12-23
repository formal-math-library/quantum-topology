/-
Words of paths in a complex that are affine in boundedly many pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusGenerators
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Topology.Subpath

/-!
# Words of subdivided paths

If the edges of a complex are short words of a presentation of its group along paths to the
vertices, then along paths to all points so are the paths inside one simplex, hence the paths that
boundedly many times cut into paths inside simplices, such as the paths with boundedly many affine
pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_paths_short_in_simplices`
* `LowDimensionalTopology.Tower.exists_word_of_pieces`
-/

open Set
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))} {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- The simplices lie in the complex. -/
theorem hull_subset (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set _)) {s} (hs : s ∈ T) :
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ P := by
  rw [hP]
  exact subset_iUnion₂_of_subset s hs subset_rfl

/-- Two points of a simplex are joined by the segment. -/
theorem exists_segment_path (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set _)) {s} (hs : s ∈ T) (x y : P)
    (hx : x.1 ∈ convexHull ℝ (s : Set _)) (hy : y.1 ∈ convexHull ℝ (s : Set _)) :
    ∃ γ : Path x y, ∀ t : I, (γ t).1 = AffineMap.lineMap x.1 y.1 (t : ℝ) := by
  have hmem : ∀ t : I, AffineMap.lineMap x.1 y.1 (t : ℝ) ∈ P :=
    fun t => hull_subset hP hs ((convex_convexHull ℝ _).lineMap_mem hx hy t.2)
  let F : C(I, P) := ⟨fun t => ⟨_, hmem t⟩,
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  exact ⟨⟨F, Subtype.ext (by simp [F]), Subtype.ext (by simp [F])⟩, fun _ => rfl⟩

/-- Two points of a simplex are joined inside it. -/
theorem exists_path_in_hull (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set _)) {s} (hs : s ∈ T) (x y : P)
    (hx : x.1 ∈ convexHull ℝ (s : Set _)) (hy : y.1 ∈ convexHull ℝ (s : Set _)) :
    ∃ γ : Path x y, ∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) :=
  let ⟨γ, hγ⟩ := exists_segment_path hP hs x y hx hy
  ⟨γ, fun t => (hγ t).symm ▸ (convex_convexHull ℝ _).lineMap_mem hx hy t.2⟩

/-- Two paths inside one simplex with the same ends are homotopic. -/
theorem homotopic_of_mem_hull (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set _)) {s} (hs : s ∈ T)
    {x y : P} {γ δ : Path x y} (hγ : ∀ t, (γ t).1 ∈ convexHull ℝ (s : Set _))
    (hδ : ∀ t, (δ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :
    γ.Homotopic δ := by
  have hsub := hull_subset hP hs
  have := (convex_convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))).contractibleSpace
    ⟨_, hγ 0⟩
  let incl : C(convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))), P) :=
    ⟨inclusion hsub, continuous_inclusion hsub⟩
  let A : convexHull ℝ (s : Set _) := ⟨x.1, by simpa using hγ 0⟩
  let B : convexHull ℝ (s : Set _) := ⟨y.1, by simpa using hγ 1⟩
  let lift : ∀ ε : Path x y, (∀ t, (ε t).1 ∈ convexHull ℝ (s : Set _)) → Path A B := fun ε hε =>
    ⟨⟨fun t => ⟨_, hε t⟩, (continuous_subtype_val.comp ε.continuous).subtype_mk _⟩,
      Subtype.ext (by simp [A]), Subtype.ext (by simp [B])⟩
  exact (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift δ hδ)).map incl

/-- **Paths to all points.**  If edges are short words, so are paths inside simplices. -/
theorem exists_paths_short_in_simplices
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) {a : P} {N K : ℕ}
    (φ : FreeGroup (Fin N) →* FundamentalGroup P a) (p : ∀ v : P, Path a v)
    (hedge : ∀ s ∈ T, ∀ u v : P, u.1 ∈ s → v.1 ∈ s → ∀ γ : Path u v,
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ w, w.toWord.length ≤ K ∧ φ w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((p u).trans γ).trans (p v).symm))) :
    ∃ q : ∀ x : P, Path a x, ∀ s ∈ T, ∀ (x y : P) (γ : Path x y),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ w, w.toWord.length ≤ 3 * K ∧ φ w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((q x).trans γ).trans (q y).symm)) := by
  classical
  have hloc : ∀ x : P, ∃ (s : Finset _) (u : P) (r : Path u x), s ∈ T ∧ u.1 ∈ s ∧
      ∀ t, (r t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 (hP ▸ x.2 :
      x.1 ∈ ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    obtain ⟨u, hu⟩ := convexHull_nonempty_iff.1 ⟨_, hx⟩
    have hus := subset_convexHull ℝ _ hu
    let u' : P := ⟨u, hull_subset hP hs hus⟩
    obtain ⟨r, hr⟩ := exists_path_in_hull hP hs u' x hus hx
    exact ⟨s, u', r, hs, hu, hr⟩
  choose S U r hS hU hr using hloc
  refine ⟨fun x => (p (U x)).trans (r x), fun s hs x y γ hγ => ?_⟩
  have hx : x.1 ∈ convexHull ℝ (s : Set _) := by simpa using hγ 0
  have hy : y.1 ∈ convexHull ℝ (s : Set _) := by simpa using hγ 1
  have hvert : ∀ z : P, z.1 ∈ convexHull ℝ (s : Set _) → ∃ w : P, w.1 ∈ s ∧ w.1 ∈ S z := by
    intro z hz
    have hzz : z.1 ∈ convexHull ℝ (S z : Set _) := by simpa using hr z 1
    obtain ⟨w, hw⟩ := convexHull_nonempty_iff.1 ⟨_, hint s hs _ (hS z) ⟨hz, hzz⟩⟩
    exact ⟨⟨w, hull_subset hP hs (subset_convexHull ℝ _ hw.1)⟩, hw.1, hw.2⟩
  obtain ⟨c, hcs, hcS⟩ := hvert x hx
  obtain ⟨d, hds, hdS⟩ := hvert y hy
  have hxS : x.1 ∈ convexHull ℝ (S x : Set _) := by simpa using hr x 1
  have hyS : y.1 ∈ convexHull ℝ (S y : Set _) := by simpa using hr y 1
  have hc₀ : c.1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := subset_convexHull ℝ _ hcs
  have hd₀ : d.1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := subset_convexHull ℝ _ hds
  obtain ⟨e₁, he₁⟩ := exists_path_in_hull hP (hS x) (U x) c
    (subset_convexHull ℝ _ (hU x)) (subset_convexHull ℝ _ hcS)
  obtain ⟨f₁, hf₁⟩ := exists_segment_path hP hs c x hc₀ hx
  obtain ⟨e₂, he₂⟩ := exists_path_in_hull hP (hS y) d (U y)
    (subset_convexHull ℝ _ hdS) (subset_convexHull ℝ _ (hU y))
  obtain ⟨f₂, hf₂⟩ := exists_segment_path hP hs y d hy hd₀
  obtain ⟨e, he⟩ := exists_path_in_hull hP hs c d hc₀ hd₀
  obtain ⟨w₁, hw₁, h₁⟩ := hedge _ (hS x) (U x) c (hU x) hcS e₁ he₁
  obtain ⟨w₂, hw₂, h₂⟩ := hedge s hs c d hcs hds e he
  obtain ⟨w₃, hw₃, h₃⟩ := hedge _ (hS y) d (U y) hdS (hU y) e₂ he₂
  refine ⟨w₃ * (w₂ * w₁), ?_, ?_⟩
  · have h := FreeGroup.norm_mul_le w₃ (w₂ * w₁)
    have h' := FreeGroup.norm_mul_le w₂ w₁
    simp only [FreeGroup.norm] at h h' hw₁ hw₂ hw₃ ⊢
    omega
  rw [map_mul, map_mul, h₁, h₂, h₃, closedLoop_mul, closedLoop_mul]
  -- the path through the vertices is homotopic to the given one
  have hline : ∀ {v w : EuclideanSpace ℝ (Fin 3)} {u : Finset (EuclideanSpace ℝ (Fin 3))} (t : I),
      v ∈ convexHull ℝ (u : Set _) → w ∈ convexHull ℝ (u : Set _) →
      AffineMap.lineMap v w (t : ℝ) ∈ convexHull ℝ (u : Set _) :=
    fun t hv hw => (convex_convexHull ℝ _).lineMap_mem hv hw t.2
  have hA : (r x).Homotopic (e₁.trans f₁) := homotopic_of_mem_hull hP (hS x) (hr x) fun t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [he₁ _, hf₁ _ ▸ hline _ (subset_convexHull ℝ _ hcS) hxS]
  have hB : (r y).symm.Homotopic (f₂.trans e₂) :=
    homotopic_of_mem_hull hP (hS y) (fun t => hr y _) fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hf₂ _ ▸ hline _ hyS (subset_convexHull ℝ _ hdS), he₂ _]
  have hM : e.Homotopic (f₁.trans (γ.trans f₂)) := by
    refine homotopic_of_mem_hull hP hs he fun t => ?_
    rw [Path.trans_apply]
    split_ifs
    · exact hf₁ _ ▸ hline _ hc₀ hx
    · rw [Path.trans_apply]
      split_ifs
      exacts [hγ _, hf₂ _ ▸ hline _ hy hd₀]
  refine congrArg FundamentalGroup.fromPath ?_
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hA,
    Path.Homotopic.Quotient.eq.2 hB, Path.Homotopic.Quotient.eq.2 hM,
    Path.Homotopic.Quotient.trans_assoc]

/-- A path cut at given times is the product of its parts. -/
theorem exists_word_of_times {Y : Type*} [TopologicalSpace Y] {a x y : Y} {N L m : ℕ}
    (φ : FreeGroup (Fin N) →* FundamentalGroup Y a) (q : ∀ z, Path a z) (γ : Path x y)
    (τ : Fin (m + 1) → I) (h0 : τ 0 = 0) (h1 : τ (Fin.last m) = 1)
    (hpart : ∀ i : Fin m, ∃ w, w.toWord.length ≤ L ∧ φ w = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((q _).trans (γ.subpath (τ i.castSucc) (τ i.succ))).trans
        (q _).symm))) :
    ∃ w, w.toWord.length ≤ m * L ∧ φ w = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((q x).trans γ).trans (q y).symm)) := by
  have key : ∀ (k : ℕ) (hk : k ≤ m), ∃ w, w.toWord.length ≤ k * L ∧
      φ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((q _).trans (γ.subpath (τ 0) (τ ⟨k, Nat.lt_succ_of_le hk⟩))).trans (q _).symm)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, by simp, ?_⟩
      rw [map_one, show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl, Path.subpath_self]
      refine congrArg FundamentalGroup.fromPath ?_
      simp [Path.Homotopic.Quotient.trans_symm]
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨w₁, hw₁, e₁⟩ := ih (by omega)
      obtain ⟨w₂, hw₂, e₂⟩ := hpart ⟨k, hk⟩
      refine ⟨w₂ * w₁, (FreeGroup.norm_mul_le _ _).trans ?_, ?_⟩
      · rw [Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add hw₁ hw₂
      rw [map_mul, e₁, e₂]
      refine (closedLoop_mul _ _ _ _ _).trans (congrArg FundamentalGroup.fromPath ?_)
      exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.hcomp (Path.Homotopic.hcomp
        (Path.Homotopic.refl _) ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩)
        (Path.Homotopic.refl _))
  obtain ⟨w, hw, hwφ⟩ := key m le_rfl
  refine ⟨w, hw, hwφ.trans ?_⟩
  have e : ∀ (u v : I), u = 0 → v = 1 → FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((q _).trans (γ.subpath u v)).trans (q _).symm)) = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((q x).trans γ).trans (q y).symm)) := by
    rintro _ _ rfl rfl
    rw [Path.subpath_zero_one]
    have : ∀ {x' y' : Y} (hx : x' = x) (hy : y' = y), FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((q x').trans (γ.cast hx hy)).trans (q y').symm)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (((q x).trans γ).trans (q y).symm)) := by
      rintro _ _ rfl rfl
      rw [Path.cast_rfl_rfl]
    exact this γ.source γ.target
  exact e _ _ h0 h1

/-- The number of parts of a path with `K` pieces in a complex with `c` simplices. -/
def partBound (K c : ℕ) : ℕ :=
  (3 * K ^ 2 + 2) ^ 2 * (2 * c) + (3 * K ^ 2 + 2)

/-- A path with boundedly many pieces is cut boundedly many times into parts inside simplices. -/
theorem exists_times_in_simplices {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {K : ℕ}
    (hK : HasPiecesOn K γ (Icc 0 1)) (hγ : ContinuousOn γ (Icc 0 1))
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ T, γ t ∈ convexHull ℝ (s : Set _)) :
    ∃ (m : ℕ) (τ : Fin (m + 1) → I), m ≤ partBound K T.card ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m, ∃ s ∈ T, ∀ t ∈ uIcc ((τ i.castSucc : I) : ℝ) (τ i.succ),
        γ t ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  obtain ⟨B, hB, hA⟩ := hK.exists_times hγ
  rw [finrank_euclideanSpace_fin] at hB
  set Q : Finset ℝ := insert 0 (insert 1 (B.filter fun p => p ∈ Icc (0 : ℝ) 1))
  have hQ : Q.card ≤ 3 * K ^ 2 + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_filter_le _ _).trans hB) 1)) 1)
  have hQI : ∀ p ∈ Q, p ∈ Icc (0 : ℝ) 1 := by
    intro p hp
    simp only [Q, Finset.mem_insert, Finset.mem_filter] at hp
    rcases hp with rfl | rfl | ⟨-, hp⟩
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, hp]
  let ends : ℝ → ℝ → Finset (EuclideanSpace ℝ (Fin 3)) → Finset ℝ := fun u v s =>
    {sInf {t ∈ Icc u v | γ t ∈ convexHull ℝ (s : Set _)},
      sSup {t ∈ Icc u v | γ t ∈ convexHull ℝ (s : Set _)}}
  set Q' : Finset ℝ :=
    (Q ∪ (Q ×ˢ Q ×ˢ T).biUnion fun p => ends p.1 p.2.1 p.2.2).filter fun p => p ∈ Icc (0 : ℝ) 1
  have h0 : (0 : ℝ) ∈ Q' := by simp [Q', Q]
  have h1 : (1 : ℝ) ∈ Q' := by simp [Q', Q]
  have hcard : Q'.card ≤ partBound K T.card := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    rw [partBound, Nat.add_comm]
    refine Nat.add_le_add ((Finset.card_biUnion_le_card_mul _ _ 2 fun p _ =>
      Finset.card_le_two).trans ?_) hQ
    rw [Finset.card_product, Finset.card_product, pow_two]
    calc Q.card * (Q.card * T.card) * 2 = Q.card * Q.card * (2 * T.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hQ hQ)
  obtain ⟨m, hm⟩ : ∃ m, Q'.card = m + 1 := ⟨Q'.card - 1, by
    have := Finset.card_pos.2 ⟨_, h0⟩; omega⟩
  let o := Q'.orderEmbOfFin hm
  have ho : ∀ i, o i ∈ Icc (0 : ℝ) 1 := fun i =>
    (Finset.mem_filter.1 (Q'.orderEmbOfFin_mem hm i)).2
  refine ⟨m, fun i => ⟨o i, ho i⟩, by omega, ?_, ?_, fun i => ?_⟩
  · refine Subtype.ext (le_antisymm ?_ (ho 0).1)
    show o 0 ≤ 0
    rw [show o 0 = Q'.min' ⟨_, h0⟩ from Finset.orderEmbOfFin_zero hm (Nat.succ_pos m)]
    exact Finset.min'_le _ _ h0
  · refine Subtype.ext (le_antisymm (ho _).2 ?_)
    show (1 : ℝ) ≤ o (Fin.last m)
    rw [show o (Fin.last m) = Q'.max' ⟨_, h0⟩ from Finset.orderEmbOfFin_last hm (Nat.succ_pos m)]
    exact Finset.le_max' _ _ h1
  set a := o i.castSucc
  set b := o i.succ
  have hab : a < b := o.strictMono Fin.castSucc_lt_succ
  have hgap : ∀ p ∈ Q', p ∉ Ioo a b := by
    intro p hp hpab
    obtain ⟨j, rfl⟩ : p ∈ range o := by rw [Finset.range_orderEmbOfFin]; exact hp
    have h₁ := o.lt_iff_lt.1 hpab.1
    have h₂ := o.lt_iff_lt.1 hpab.2
    rw [Fin.lt_def] at h₁ h₂
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega
  have ha : a ∈ Icc (0 : ℝ) 1 := ho _
  have hb : b ∈ Icc (0 : ℝ) 1 := ho _
  have hQQ : ∀ p ∈ Q, p ∉ Ioo a b := fun p hp =>
    hgap p (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hp, hQI p hp⟩)
  -- the interval of breakpoints around the part
  set L := Q.filter (· ≤ a)
  set R := Q.filter (b ≤ ·)
  have hL : L.Nonempty := ⟨0, by simp [L, Q, ha.1]⟩
  have hR : R.Nonempty := ⟨1, by simp [R, Q, hb.2]⟩
  set u := L.max' hL
  set v := R.min' hR
  obtain ⟨huQ, hua⟩ := Finset.mem_filter.1 (L.max'_mem hL)
  obtain ⟨hvQ, hbv⟩ := Finset.mem_filter.1 (R.min'_mem hR)
  obtain ⟨A, hAeq⟩ := hA u v (hQI u huQ).1 ((hua.trans_lt hab).trans_le hbv) (hQI v hvQ).2
    fun p hp hpuv => by
      have hpQ : p ∈ Q := by
        simp only [Q, Finset.mem_insert, Finset.mem_filter]
        exact Or.inr (Or.inr ⟨hp, ((hQI u huQ).1.trans hpuv.1.le),
          hpuv.2.le.trans (hQI v hvQ).2⟩)
      rcases le_or_gt p a with h | h
      · exact (Finset.le_max' L p (Finset.mem_filter.2 ⟨hpQ, h⟩)).not_gt hpuv.1
      rcases le_or_gt b p with h' | h'
      · exact (Finset.min'_le R p (Finset.mem_filter.2 ⟨hpQ, h'⟩)).not_gt hpuv.2
      exact hQQ p hpQ ⟨h, h'⟩
  obtain ⟨s, hs, hmid⟩ := hcov ((a + b) / 2) ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  refine ⟨s, hs, ?_⟩
  set J := {t ∈ Icc u v | γ t ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))}
  have hJ : J = Icc u v ∩ A ⁻¹' convexHull ℝ (s : Set _) := by
    ext t
    exact and_congr_right fun ht => by rw [mem_preimage, ← hAeq ht]
  have hJconv : Convex ℝ J :=
    hJ ▸ (convex_Icc u v).inter ((convex_convexHull ℝ _).affine_preimage A)
  have hJclosed : IsClosed J := hJ ▸ isClosed_Icc.inter
    ((s.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage A.continuous_of_finiteDimensional)
  have hJne : J.Nonempty := ⟨(a + b) / 2, ⟨⟨by linarith, by linarith⟩, hmid⟩⟩
  have hbb : BddBelow J := ⟨u, fun t ht => ht.1.1⟩
  have hba : BddAbove J := ⟨v, fun t ht => ht.1.2⟩
  have hinf := hJclosed.csInf_mem hJne hbb
  have hsup := hJclosed.csSup_mem hJne hba
  have hend : ∀ p ∈ ends u v s, p ∈ Icc u v → p ∉ Ioo a b := fun p hp hpuv =>
    hgap p (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨(u, v, s), Finset.mem_product.2 ⟨huQ, Finset.mem_product.2 ⟨hvQ, hs⟩⟩, hp⟩),
      (hQI u huQ).1.trans hpuv.1, hpuv.2.trans (hQI v hvQ).2⟩)
  have hmJ : (a + b) / 2 ∈ J := ⟨⟨by linarith, by linarith⟩, hmid⟩
  have hlo : sInf J ≤ a := by
    by_contra h
    exact hend _ (Finset.mem_insert_self _ _) hinf.1
      ⟨not_le.1 h, (csInf_le hbb hmJ).trans_lt (by linarith)⟩
  have hhi : b ≤ sSup J := by
    by_contra h
    exact hend _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hsup.1
      ⟨(by linarith : a < (a + b) / 2).trans_le (le_csSup hba hmJ), not_le.1 h⟩
  intro t ht
  rw [uIcc_of_le hab.le] at ht
  exact (hJconv.ordConnected.out hinf hsup ⟨hlo.trans ht.1, ht.2.trans hhi⟩).2

/-- **Paths with boundedly many pieces are short words.** -/
theorem exists_word_of_pieces (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {a x y : P} {N L K : ℕ} (φ : FreeGroup (Fin N) →* FundamentalGroup P a)
    (q : ∀ z : P, Path a z)
    (hq : ∀ s ∈ T, ∀ (x y : P) (γ : Path x y),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ w, w.toWord.length ≤ L ∧ φ w = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((q x).trans γ).trans (q y).symm)))
    (γ : Path x y) {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContinuousOn c (Icc 0 1))
    (hcK : HasPiecesOn K c (Icc 0 1)) (hγ : ∀ t : I, (γ t).1 = c t) :
    ∃ w, w.toWord.length ≤ partBound K T.card * L ∧ φ w = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (((q x).trans γ).trans (q y).symm)) := by
  obtain ⟨m, τ, hm, h0, h1, hτ⟩ := exists_times_in_simplices (T := T) hcK hc fun t ht => by
    obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (hP ▸ (γ ⟨t, ht⟩).2 :
      (γ ⟨t, ht⟩).1 ∈ ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    exact ⟨s, hs, hγ ⟨t, ht⟩ ▸ h⟩
  obtain ⟨w, hw, hwφ⟩ := exists_word_of_times φ q γ τ h0 h1 fun i => by
    obtain ⟨s, hs, hts⟩ := hτ i
    refine hq s hs _ _ _ fun t => ?_
    obtain ⟨u, hu, hut⟩ : γ.subpath (τ i.castSucc) (τ i.succ) t ∈
        γ '' uIcc (τ i.castSucc) (τ i.succ) :=
      Path.range_subpath γ _ _ ▸ mem_range_self t
    rw [← hut, hγ]
    exact hts _ hu
  exact ⟨w, hw.trans (Nat.mul_le_mul_right L hm), hwφ⟩

end LowDimensionalTopology.Tower

end
