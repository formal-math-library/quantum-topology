import Canon.Lemmas.DefectTQFT.Bord.ModelFacets

/-!
# Joins of isomorphic spheres

The join of a plain sphere with a decorated sphere depends, up to isomorphism, on the class of the
decorated sphere alone.

* `DefectTQFT.DefectDataSanity.frameDet_union`: the determinant of a block triangular frame.
* `DefectTQFT.DefectDataSanity.exists_join_point`: the points of a join.
* `DefectTQFT.DefectDataSanity.equivalent_joinSphere`: joins of isomorphic spheres are isomorphic.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i} {o : ℤˣ}

/-- The listing of a disjoint union that lists the first set and then the second has the sign of
the shuffle. -/
theorem neg_one_pow_inversions_sort_append (A B : Finset ℕ) :
    (-1 : ℤˣ) ^ inversions (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) = shuffleSign A B := by
  rw [inversions_append (sort_nodup _ _) (sort_nodup _ _), inversions_eq_zero (pairwise_sort _ _),
    inversions_eq_zero (pairwise_sort _ _), shuffleSign, sort_toFinset, sort_toFinset, zero_add,
    zero_add]

/-- The determinant of the places of a disjoint union, the second part having no coordinates in
the first part of the target. -/
theorem frameDet_union {s t A B A' B' : Finset ℕ} {a b k : ℕ} (hs : s.card = k) (ht : t.card = k)
    (hsAB : s = A ∪ B) (htAB : t = A' ∪ B') (hAB : Disjoint A B) (hAB' : Disjoint A' B')
    (hA : A.card = a) (hB : B.card = b) (hA' : A'.card = a) (hB' : B'.card = b)
    (p : ℕ → ℕ → ℝ) (h0 : ∀ v ∈ B, ∀ l ∈ A', p v l = 0) :
    frameDet t ht (fun j => p (s.orderEmbOfFin hs j)) =
      ((shuffleSign A B : ℤ) : ℝ) * ((shuffleSign A' B' : ℤ) : ℝ) *
        (frameDet A' hA' (fun j => p (A.orderEmbOfFin hA j)) *
          frameDet B' hB' fun j => p (B.orderEmbOfFin hB j)) := by
  subst hsAB htAB
  obtain rfl : k = a + b := by rw [← hs, card_union_of_disjoint hAB, hA, hB]
  have hnd : ∀ {C D : Finset ℕ}, Disjoint C D →
      (C.sort (· ≤ ·) ++ D.sort (· ≤ ·)).Nodup := fun {C D} h =>
    List.nodup_append'.2 ⟨sort_nodup _ _, sort_nodup _ _, fun x hx hy =>
      disjoint_left.1 h ((mem_sort _).1 hx) ((mem_sort _).1 hy)⟩
  have hls : ∀ C D : Finset ℕ, (C.sort (· ≤ ·) ++ D.sort (· ≤ ·)).toFinset = C ∪ D :=
    fun C D => by rw [List.toFinset_append, sort_toFinset, sort_toFinset]
  have hl : ∀ {C D : Finset ℕ} (hC : C.card = a) (hD : D.card = b) (i : Fin a),
      (C.sort (· ≤ ·) ++ D.sort (· ≤ ·)).getD (Fin.castAdd b i) 0 = C.orderEmbOfFin hC i :=
    fun {C D} hC hD i => by
      rw [List.getD_append _ _ _ _ (by simp [hC]), List.getD_eq_getElem _ _ (by simp [hC])]
      rfl
  have hr : ∀ {C D : Finset ℕ} (hC : C.card = a) (hD : D.card = b) (i : Fin b),
      (C.sort (· ≤ ·) ++ D.sort (· ≤ ·)).getD (Fin.natAdd a i) 0 = D.orderEmbOfFin hD i :=
    fun {C D} hC hD i => by
      rw [List.getD_append_right _ _ _ _ (by simp [hC]), List.getD_eq_getElem _ _ (by simp [hC, hD])]
      simp [hC, orderEmbOfFin_apply]
  have h1 := det_listing ht (hnd hAB') (hls A' B') fun i l => p ((A ∪ B).orderEmbOfFin hs i) l
  have h2 := det_listing hs (hnd hAB) (hls A B) fun j v =>
    p v ((A'.sort (· ≤ ·) ++ B'.sort (· ≤ ·)).getD j 0)
  rw [neg_one_pow_inversions_sort_append] at h1 h2
  have h3 : (Matrix.of fun i j : Fin (a + b) =>
      p ((A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).getD j 0)
        ((A'.sort (· ≤ ·) ++ B'.sort (· ≤ ·)).getD i 0)).det =
      frameDet A' hA' (fun j => p (A.orderEmbOfFin hA j)) *
          frameDet B' hB' fun j => p (B.orderEmbOfFin hB j) := by
    rw [← Matrix.det_transpose, ← Matrix.det_reindex_self finSumFinEquiv.symm]
    rw [show Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (Matrix.transpose
      (Matrix.of fun i j : Fin (a + b) =>
      p ((A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).getD j 0)
        ((A'.sort (· ≤ ·) ++ B'.sort (· ≤ ·)).getD i 0))) = Matrix.fromBlocks
        (Matrix.of fun i j => p (A.orderEmbOfFin hA i) (A'.orderEmbOfFin hA' j))
        (Matrix.of fun i j => p (A.orderEmbOfFin hA i) (B'.orderEmbOfFin hB' j)) 0
        (Matrix.of fun i j => p (B.orderEmbOfFin hB i) (B'.orderEmbOfFin hB' j)) from ?_,
      Matrix.det_fromBlocks_zero₂₁]
    · rfl
    · ext (i | i) (j | j) <;>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
          Matrix.of_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          hl hA hB, hl hA' hB', hr hA hB, hr hA' hB', Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      exact h0 _ (orderEmbOfFin_mem _ _ _) _ (orderEmbOfFin_mem _ _ _)
  rw [h3, ← Matrix.det_transpose (Matrix.of fun i j : Fin (a + b) =>
    p ((A ∪ B).orderEmbOfFin hs j) ((A'.sort (· ≤ ·) ++ B'.sort (· ≤ ·)).getD i 0))] at h2
  rw [h2]
  have h4 : frameDet (A' ∪ B') ht (fun j => p ((A ∪ B).orderEmbOfFin hs j)) =
      ((shuffleSign A' B' : ℤ) : ℝ) * (Matrix.of fun i j : Fin (a + b) =>
        p ((A ∪ B).orderEmbOfFin hs i) ((A'.sort (· ≤ ·) ++ B'.sort (· ≤ ·)).getD j 0)).det := by
    rw [h1, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
    rfl
  rw [h4, mul_right_comm, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, Int.cast_one, one_mul, mul_comm]
  rfl

theorem orderEmbOfFin_image {f : ℕ → ℕ} (hf : StrictMono f) {A : Finset ℕ} {a : ℕ}
    (hA : A.card = a) (hfA : (A.image f).card = a) (i : Fin a) :
    (A.image f).orderEmbOfFin hfA i = f (A.orderEmbOfFin hA i) :=
  (congrFun (orderEmbOfFin_unique hfA (fun j => mem_image_of_mem f (orderEmbOfFin_mem A hA j))
    (hf.comp (A.orderEmbOfFin hA).strictMono)) i).symm

/-- The determinant in renamed coordinates. -/
theorem frameDet_image {f : ℕ → ℕ} (hf : StrictMono f) {A : Finset ℕ} {a : ℕ} (hA : A.card = a)
    (hfA : (A.image f).card = a) (p : Fin a → ℕ → ℝ) :
    frameDet (A.image f) hfA p = frameDet A hA fun j l => p j (f l) := by
  simp only [frameDet, orderEmbOfFin_image hf hA hfA]

theorem strictMono_odd : StrictMono fun a : ℕ => 2 * a + 1 := fun a b h => by
  show 2 * a + 1 < 2 * b + 1
  omega

variable {R S : StratifiedComplex L (x.1 + 1)}

theorem mem_faces_joinSphere {u : Finset ℕ} : u ∈ (joinSphere c x o S).faces ↔
    u ≠ ∅ ∧ evenPart u ⊂ range (x.1 + 1 - c + 1) ∧ c ≤ (x.1 : ℕ) + 1 ∧
      (oddPart u = ∅ ∨ oddPart u ∈ S.faces) := by
  refine ⟨fun h => ?_, fun ⟨h0, hE, hc, h⟩ => ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨h0, hE, hc, h⟩ := label_joinSphere_eq hy
    exact ⟨h0, hE, hc, h.imp And.left fun h => by rw [mem_faces, h.2]; rfl⟩
  · rcases h with h | h
    · rw [mem_faces, label_joinSphere_of h0 hE hc (.inl ⟨h, rfl⟩)]; rfl
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
      rw [mem_faces, label_joinSphere_of h0 hE hc (.inr ⟨(nonempty_of_mem_faces h).ne_empty, hy⟩)]
      rfl

theorem label_joinSphere {u : Finset ℕ} (hu : u ∈ (joinSphere c x o S).faces) :
    (joinSphere c x o S).label u = if oddPart u = ∅ then some x else S.label (oddPart u) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨-, -, -, h⟩ := label_joinSphere_eq hy
  rw [hy]
  rcases h with ⟨h, rfl⟩ | ⟨h, h'⟩
  · rw [if_pos h]
  · rw [if_neg h, h']

/-- A top simplex of a join that leaves the plain sphere consists of a facet of that and of a top
simplex of the other sphere. -/
theorem isTop_oddPart {u : Finset ℕ} (hu : (joinSphere c x o S).IsTop u) (h : oddPart u ≠ ∅) :
    (evenPart u).card + c = x.1 + 1 ∧ S.IsTop (oddPart u) := by
  obtain ⟨y, hy, hyc⟩ := hu
  obtain ⟨-, hE, hc, h'⟩ := label_joinSphere_eq hy
  obtain ⟨-, hSy⟩ := h'.resolve_left fun h'' => h h''.1
  have h1 := S.card_le hSy
  have h2 := card_lt_card hE
  have h3 := card_parts u
  rw [card_range] at h2
  exact ⟨by omega, y, hSy, by omega⟩

/-- A point of a join that is not in the plain sphere lies over a point of the other sphere. -/
theorem exists_odd_point (z : (joinSphere c x o S).Space)
    (hz : oddPart ((joinSphere c x o S).support z.1) ≠ ∅) :
    ∃ (β : ℝ) (b : S.Space), 0 < β ∧ (∀ k, z.1 (2 * k + 1) = β * b.1 k) ∧
      S.support b.1 = oddPart ((joinSphere c x o S).support z.1) := by
  set s := (joinSphere c x o S).support z.1 with hs
  obtain ⟨-, -, -, h⟩ := mem_faces_joinSphere.1 z.2.2.2.1
  have hO : oddPart s ∈ S.faces := h.resolve_left hz
  have hmem : ∀ k, k ∈ oddPart s ↔ z.1 (2 * k + 1) ≠ 0 := fun k => by
    rw [mem_oddPart, hs, ne_zero_iff_mem_support]
  have hpos : 0 < ∑ k ∈ oddPart s, z.1 (2 * k + 1) :=
    sum_pos (fun k hk => (z.2.1 _).lt_of_ne' ((hmem k).1 hk)) (nonempty_of_mem_faces hO)
  refine ⟨_, ⟨fun k => z.1 (2 * k + 1) / ∑ k ∈ oddPart s, z.1 (2 * k + 1),
    mem_points_of_mem_faces hO (fun k => div_nonneg (z.2.1 _) hpos.le) (fun k hk => ?_)
    (by rw [← Finset.sum_div, div_self hpos.ne'])⟩, hpos, fun k => ?_, ?_⟩
  · rw [not_not.1 (mt (hmem k).2 hk), zero_div]
  · rw [mul_div_cancel₀ _ hpos.ne']
  · ext k
    rw [← ne_zero_iff_mem_support, hmem]
    simp [hpos.ne']

/-- A map of the spheres gives one of their joins, the identity on the plain sphere. -/
theorem exists_join_point (φ : R.Space → S.Space) (hφ : ∀ b, S.labelAt (φ b) = R.labelAt b)
    (z : (joinSphere c x o R).Space) : ∃ w : (joinSphere c x o S).Space,
      (∀ k, w.1 (2 * k) = z.1 (2 * k)) ∧
      (joinSphere c x o S).labelAt w = (joinSphere c x o R).labelAt z ∧
      ((∀ k, w.1 (2 * k + 1) = 0 ∧ z.1 (2 * k + 1) = 0) ∨ ∃ (β : ℝ) (b : R.Space), 0 < β ∧
        ∀ k, z.1 (2 * k + 1) = β * b.1 k ∧ w.1 (2 * k + 1) = β * (φ b).1 k) := by
  set s := (joinSphere c x o R).support z.1 with hs
  obtain ⟨h0, hE, hc, -⟩ := mem_faces_joinSphere.1 z.2.2.2.1
  have hmem : ∀ v, v ∈ s ↔ z.1 v ≠ 0 := fun v => (ne_zero_iff_mem_support z v).symm
  have hsplit : ∀ (f : ℕ → ℝ) (A B : Finset ℕ), ∑ v ∈ A.image (2 * ·) ∪ B.image (2 * · + 1), f v =
      ∑ k ∈ A, f (2 * k) + ∑ k ∈ B, f (2 * k + 1) := fun f A B => by
    rw [sum_union (disjoint_parts A B).symm, sum_image fun a _ b _ h => by simpa using h,
      sum_image fun a _ b _ h => by simpa using h]
  have hsum : ∑ k ∈ evenPart s, z.1 (2 * k) + ∑ k ∈ oddPart s, z.1 (2 * k + 1) = 1 := by
    rw [← hsplit, ← eq_union_parts]
    exact sum_eq_one _ z (subset_vertexFinset z.2.2.2.1) subset_rfl
  by_cases hO : oddPart s = ∅
  · have hz : ∀ k, z.1 (2 * k + 1) = 0 := fun k => by
      by_contra h
      have := mem_oddPart.2 ((hmem _).2 h)
      simp [hO] at this
    have hsf : s ∈ (joinSphere c x o S).faces := mem_faces_joinSphere.2 ⟨h0, hE, hc, .inl hO⟩
    have hw : z.1 ∈ (joinSphere c x o S).points := mem_points_of_mem_faces hsf z.2.1
      (fun v hv => not_not.1 (mt (hmem v).2 hv))
      (sum_eq_one _ z (subset_vertexFinset z.2.2.2.1) subset_rfl)
    refine ⟨⟨z.1, hw⟩, fun _ => rfl, ?_, .inl fun k => ⟨hz k, hz k⟩⟩
    have hsupp : (joinSphere c x o S).support z.1 = s := by
      ext v
      rw [hmem, ← ne_zero_iff_mem_support ⟨z.1, hw⟩]
    rw [labelAt, labelAt, hsupp, label_joinSphere hsf, ← hs, label_joinSphere z.2.2.2.1, ← hs,
      if_pos hO, if_pos hO]
  · obtain ⟨β, b, hβ, hb, hbs⟩ := exists_odd_point z hO
    set O' := S.support (φ b).1 with hO'
    set t := (evenPart s).image (2 * ·) ∪ O'.image (2 * · + 1) with ht
    have hev : evenPart t = evenPart s := by
      ext v; simp [ht, mem_evenPart, mem_image]; omega
    have hod : oddPart t = O' := by
      ext v; simp [ht, mem_oddPart, mem_image]; omega
    have htf : t ∈ (joinSphere c x o S).faces := mem_faces_joinSphere.2
      ⟨fun h => (nonempty_of_mem_faces (φ b).2.2.2.1).ne_empty (by rw [← hO', ← hod, h]; rfl),
        by rwa [hev], hc, .inr (by rw [hod]; exact (φ b).2.2.2.1)⟩
    let w : ℕ → ℝ := fun v => if v % 2 = 0 then z.1 v else β * (φ b).1 (v / 2)
    have hwe : ∀ k, w (2 * k) = z.1 (2 * k) := fun k => by simp [w]
    have hwo : ∀ k, w (2 * k + 1) = β * (φ b).1 k := fun k => by
      simp [w, Nat.add_mod, show (2 * k + 1) / 2 = k by omega]
    have hmt : ∀ v, v ∈ t ↔ w v ≠ 0 := fun v => by
      rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
      · rw [← mem_evenPart, hev, mem_evenPart, hmem, hwe]
      · rw [← mem_oddPart, hod, hO', ← ne_zero_iff_mem_support, hwo]
        simp [hβ.ne']
    have hw : w ∈ (joinSphere c x o S).points := by
      refine mem_points_of_mem_faces htf (fun v => ?_) (fun v hv => not_not.1 (mt (hmt v).2 hv)) ?_
      · simp only [w]
        split_ifs
        exacts [z.2.1 v, mul_nonneg hβ.le ((φ b).2.1 _)]
      · rw [ht, hsplit, ← hsum]
        simp only [hwe, hwo, hb, ← mul_sum]
        rw [sum_eq_one S (φ b) (subset_vertexFinset (φ b).2.2.2.1) subset_rfl, ← hbs,
          sum_eq_one R b (subset_vertexFinset b.2.2.2.1) subset_rfl]
    refine ⟨⟨w, hw⟩, hwe, ?_, .inr ⟨β, b, hβ, fun k => ⟨hb k, hwo k⟩⟩⟩
    have hsupp : (joinSphere c x o S).support w = t := by
      ext v
      rw [hmt, ← ne_zero_iff_mem_support ⟨w, hw⟩]
    have hne : O' ≠ ∅ := (nonempty_of_mem_faces (φ b).2.2.2.1).ne_empty
    rw [labelAt, labelAt, hsupp, label_joinSphere htf, ← hs, label_joinSphere z.2.2.2.1, ← hs,
      if_neg hO, hod, if_neg hne, ← hbs]
    exact hφ b

/-- A subdivision of the transverse sphere does not change the class of the join. -/
theorem equivalent_joinSphere_of_chart {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ S.Space}
    (H : IsLinearChart R S g h) (o : ℤˣ) :
    Equivalent (joinSphere c x o R) (joinSphere c x o S) := by
  classical
  set P := joinSphere c x o R with hP
  set Q := joinSphere c x o S with hQ
  let g₁ : ℕ → ℕ → ℝ := fun v => if v % 2 = 0 then Pi.single v 1 else
    fun l => if l % 2 = 0 then 0 else g (v / 2) (l / 2)
  have hge : ∀ k, g₁ (2 * k) = Pi.single (2 * k) 1 := fun k => if_pos (by omega)
  have hgo : ∀ k, g₁ (2 * k + 1) = fun l => if l % 2 = 0 then 0 else g k (l / 2) := fun k => by
    simp [g₁, Nat.add_mod, show (2 * k + 1) / 2 = k by omega]
  have hgoo : ∀ k l, g₁ (2 * k + 1) (2 * l + 1) = g k l := fun k l => by
    simp [hgo, Nat.add_mod, show (2 * l + 1) / 2 = l by omega]
  -- the places of the points
  have heval : ∀ (z : P.Space) (w : ℕ → ℝ), (∀ k, w (2 * k) = z.1 (2 * k)) →
      ((∀ k, w (2 * k + 1) = 0 ∧ z.1 (2 * k + 1) = 0) ∨ ∃ (β : ℝ) (b : R.Space), 0 < β ∧
        ∀ k, z.1 (2 * k + 1) = β * b.1 k ∧ w (2 * k + 1) = β * (h b).1 k) →
      evalAt P g₁ z = w := by
    intro z w hwe hwo
    set s := P.support z.1 with hs
    have hmem : ∀ v, v ∈ s ↔ z.1 v ≠ 0 := fun v => (ne_zero_iff_mem_support z v).symm
    have hsum : ∀ l, evalAt P g₁ z l = ∑ k ∈ evenPart s, z.1 (2 * k) * g₁ (2 * k) l +
        ∑ k ∈ oddPart s, z.1 (2 * k + 1) * g₁ (2 * k + 1) l := fun l => by
      rw [evalAt_eq_sum P g₁ z (subset_vertexFinset z.2.2.2.1) subset_rfl, ← hs]
      conv_lhs => rw [eq_union_parts s]
      rw [sum_union (disjoint_parts _ _).symm, sum_image fun a _ b _ h => by simpa using h,
        sum_image fun a _ b _ h => by simpa using h]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    funext l
    rw [hsum]
    rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
    · rw [hwe, sum_eq_zero (s := oddPart s) fun j _ => by simp [hgo], add_zero]
      by_cases hk : k ∈ evenPart s
      · rw [sum_eq_single_of_mem k hk fun j _ hj => by
          rw [hge, Pi.single_eq_of_ne (by omega), mul_zero], hge, Pi.single_eq_same, mul_one]
      · rw [sum_eq_zero fun j hj => by
          rw [hge, Pi.single_eq_of_ne (fun h : 2 * k = 2 * j => hk (by
            rwa [show k = j by omega])), mul_zero]]
        exact (not_not.1 (mt (hmem _).2 (mt mem_evenPart.2 hk))).symm
    · rw [sum_eq_zero (s := evenPart s) fun j _ => by
        rw [hge, Pi.single_eq_of_ne (by omega), mul_zero], zero_add]
      simp only [hgoo]
      rcases hwo with hwo | ⟨β, b, hβ, hwo⟩
      · rw [(hwo k).1, sum_eq_zero fun j _ => by rw [(hwo j).2, zero_mul]]
      · have hbO : ∀ j, j ∈ oddPart s ↔ b.1 j ≠ 0 := fun j => by
          rw [mem_oddPart, hmem, (hwo j).1]
          simp [hβ.ne']
        rw [(hwo k).2, H.eval, evalAt]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        refine (sum_congr rfl fun j _ => by rw [(hwo j).1, mul_assoc]).trans
          (sum_subset (fun j hj => ?_) fun j _ hj => ?_)
        · by_contra hj'
          exact (hbO j).1 hj (b.2.2.1 j hj')
        · rw [not_not.1 (mt (hbO j).2 hj), zero_mul, mul_zero]
  let g₂ : ℕ → ℕ → ℝ := fun v => Pi.single v 1
  have heval' : ∀ w : Q.Space, evalAt Q g₂ w = w.1 := fun w => by
    funext l
    simp only [evalAt, g₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq]
    split_ifs with hl
    · rfl
    · exact (w.2.2.1 l hl).symm
  have hto := fun z : P.Space => exists_join_point (o := o) h H.labelAt_eq z
  have hinj : Function.Injective (evalAt P g₁) := fun z z' e => by
    obtain ⟨w, hwe, -, hwo⟩ := hto z
    obtain ⟨w', hwe', -, hwo'⟩ := hto z'
    rw [heval z w.1 hwe hwo, heval z' w'.1 hwe' hwo'] at e
    have hone : ∀ b : S.Space, ∑ k ∈ S.vertexFinset, b.1 k = 1 := fun b => b.2.2.2.2
    have hodd : ∀ k, z.1 (2 * k + 1) = z'.1 (2 * k + 1) := by
      rcases hwo with hwo | ⟨β, b, hβ, hwo⟩ <;> rcases hwo' with hwo' | ⟨β', b', hβ', hwo'⟩
      · exact fun k => (hwo k).2.trans (hwo' k).2.symm
      · have h0 : ∀ k, (h b').1 k = 0 := fun k => by
          have := (congrFun e (2 * k + 1)).symm.trans (hwo k).1
          rw [(hwo' k).2] at this
          exact (mul_eq_zero.1 this).resolve_left hβ'.ne'
        simpa [h0] using hone (h b')
      · have h0 : ∀ k, (h b).1 k = 0 := fun k => by
          have := (congrFun e (2 * k + 1)).trans (hwo' k).1
          rw [(hwo k).2] at this
          exact (mul_eq_zero.1 this).resolve_left hβ.ne'
        simpa [h0] using hone (h b)
      · have h0 : ∀ k, β * (h b).1 k = β' * (h b').1 k := fun k => by
          rw [← (hwo k).2, ← (hwo' k).2, e]
        have hββ : β = β' := by
          rw [← mul_one β, ← hone (h b), mul_sum, sum_congr rfl fun k _ => h0 k, ← mul_sum,
            hone, mul_one]
        subst hββ
        obtain rfl : b = b' := h.injective (Subtype.ext (funext fun k =>
          mul_left_cancel₀ hβ.ne' (h0 k)))
        exact fun k => (hwo k).1.trans (hwo' k).1.symm
    refine Subtype.ext (funext fun v => ?_)
    rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
    · rw [← hwe, ← hwe', e]
    · exact hodd k
  have hinj' : Function.Injective (evalAt Q g₂) := fun w w' e =>
    Subtype.ext ((heval' w).symm.trans (e.trans (heval' w')))
  have hrange : Set.range (evalAt P g₁) = Set.range (evalAt Q g₂) := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun z => ?_)
      (Set.range_subset_iff.2 fun w => ?_)
    · obtain ⟨w, hwe, -, hwo⟩ := hto z
      exact ⟨w, (heval' w).trans (heval z w.1 hwe hwo).symm⟩
    · obtain ⟨z, hze, -, hzo⟩ := exists_join_point (o := o) h.symm
        (fun b => by rw [← H.labelAt_eq, h.apply_symm_apply]) w
      refine ⟨z, (heval z w.1 (fun k => (hze k).symm) ?_).trans (heval' w).symm⟩
      refine hzo.imp (fun hzo k => (hzo k).symm) fun ⟨β, b, hβ, hzo⟩ => ⟨β, h.symm b, hβ, fun k =>
        ⟨(hzo k).2, by rw [(hzo k).1, h.apply_symm_apply]⟩⟩
  refine ⟨isoOfEmbeddings P Q g₁ g₂ hinj hinj' hrange (fun z w e => ?_) ?_⟩
  · obtain ⟨w', hwe, hl, hwo⟩ := hto z
    rw [heval', heval z w'.1 hwe hwo] at e
    obtain rfl := Subtype.ext e
    exact hl
  intro s t k hs ht M hsT htT hM hM1 hrow
  obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hrow
  have hmem : ∀ v ∈ s, ∀ l, g₁ v l ≠ 0 → l ∈ t := fun v hv l hl => by
    obtain ⟨j, rfl⟩ : ∃ j, s.orderEmbOfFin hs j = v :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
    exact by_contra fun h => hl (hsupp j l h)
  have hE : evenPart s ⊆ evenPart t := fun e he => mem_evenPart.2
    (hmem _ (mem_evenPart.1 he) _ (by rw [hge, Pi.single_eq_same]; exact one_ne_zero))
  have hcs := card_parts s
  have hct := card_parts t
  have hEt : (evenPart t).card < x.1 + 1 - c + 1 := by
    obtain ⟨-, h, -⟩ := mem_faces_joinSphere.1 htT.mem_faces
    simpa using card_lt_card h
  have hone : ∀ (B : Finset ℕ) (b : ℕ) (hB : B.card = b), (∀ v ∈ B, v % 2 = 0) →
      frameDet B hB (fun j => g₁ (B.orderEmbOfFin hB j)) = 1 := fun B b hB hB0 => by
    rw [frameDet, ← Matrix.det_one (n := Fin b)]
    congr 1
    ext i j
    have hgi : g₁ (B.orderEmbOfFin hB i) = Pi.single (B.orderEmbOfFin hB i) 1 :=
      if_pos (hB0 _ (orderEmbOfFin_mem B hB i))
    rw [Matrix.of_apply, hgi, Matrix.one_apply, Pi.single_apply]
    exact if_congr ((B.orderEmbOfFin hB).injective.eq_iff.trans eq_comm) rfl rfl
  by_cases hO : oddPart s = ∅
  · have hev : ∀ v ∈ s, v % 2 = 0 := fun v hv => by
      rcases Nat.even_or_odd' v with ⟨e, rfl | rfl⟩
      · omega
      · have := mem_oddPart.2 hv
        simp [hO] at this
    obtain rfl : s = t := eq_of_subset_of_card_le (fun v hv => by
      obtain ⟨e, rfl⟩ : ∃ e, v = 2 * e := ⟨v / 2, by have := hev v hv; omega⟩
      exact mem_evenPart.1 (hE (mem_evenPart.2 hv))) (by omega)
    rw [hone s k ht hev, mul_one] at hdet
    rw [hdet, orient_joinSphere hsT, orient_joinSphere htT, if_pos hO, if_pos hO, mul_one,
      ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  obtain ⟨hEs, hOs⟩ := isTop_oddPart hsT hO
  have hOc : 0 < (oddPart s).card := card_pos.2 (nonempty_iff_ne_empty.2 hO)
  have hO' : oddPart t ≠ ∅ := fun h => by
    rw [h, card_empty] at hct
    omega
  obtain ⟨hEt', hOt⟩ := isTop_oddPart htT hO'
  have hEE : evenPart s = evenPart t := eq_of_subset_of_card_le hE (by omega)
  have hcO : ∀ B : Finset ℕ, (B.image (2 * · + 1)).card = B.card := fun B =>
    card_image_of_injective _ fun a b h => by simpa using h
  have hOO : (oddPart t).card = (oddPart s).card := by rw [hEE] at hcs; omega
  have hf := frameDet_union hs ht ((eq_union_parts s).trans (Finset.union_comm _ _))
    ((eq_union_parts t).trans (by rw [hEE, Finset.union_comm])) (disjoint_parts _ _)
    (disjoint_parts (evenPart s) (oddPart t)) (hcO _) rfl ((hcO _).trans hOO) rfl g₁
    fun v hv l hl => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hv
      obtain ⟨b, -, rfl⟩ := mem_image.1 hl
      rw [hge, Pi.single_eq_of_ne (by omega)]
  rw [hone _ _ _ fun v hv => by obtain ⟨a, -, rfl⟩ := mem_image.1 hv; omega, mul_one,
    frameDet_image strictMono_odd hOO] at hf
  simp only [orderEmbOfFin_image strictMono_odd rfl, hgoo] at hf
  rw [hf] at hdet
  have hpos := H.orient_pos _ _ _ rfl hOO hOs hOt (fun j l hl => by
    by_contra h0
    refine hl (mem_oddPart.2 (hmem _ (mem_oddPart.1 (orderEmbOfFin_mem (oddPart s) rfl j)) _ ?_))
    rwa [hgoo]) fun h0 => by rw [h0, mul_zero, mul_zero] at hdet; exact zero_ne_one hdet
  have ho := (orient_joinSphere hsT).trans (by rw [if_neg hO])
  have ho' := (orient_joinSphere htT).trans (by rw [if_neg hO', ← hEE])
  set D := frameDet (oddPart t) hOO fun j => g ((oddPart s).orderEmbOfFin rfl j)
  generalize shuffleSign ((oddPart s).image (2 * · + 1)) ((evenPart s).image (2 * ·)) = σ at ho hdet
  generalize shuffleSign ((oddPart t).image (2 * · + 1)) ((evenPart s).image (2 * ·)) = σ' at ho' hdet
  generalize (-1 : ℤˣ) ^ ((range (x.1 + 1 - c + 1) \ evenPart s).sum id) = τ at ho ho'
  refine (mul_pos_iff_of_pos_right hpos).1 (lt_of_lt_of_eq one_pos ?_)
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := fun u => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [hP, hQ, ho, ho']
  calc (1 : ℝ) = ((o : ℤ) : ℝ) * ((o : ℤ) : ℝ) * (((τ : ℤ) : ℝ) * ((τ : ℤ) : ℝ)) *
        (((R.orient (oddPart s) : ℤ) : ℝ) * ((R.orient (oddPart s) : ℤ) : ℝ)) *
        (((S.orient (oddPart t) : ℤ) : ℝ) * ((S.orient (oddPart t) : ℤ) : ℝ)) *
        (M.det * (((σ : ℤ) : ℝ) * ((σ' : ℤ) : ℝ) * D)) := by
        rw [hsq, hsq, hsq, hsq, hdet]
        norm_num
    _ = _ := by push_cast; ring

/-- Isomorphic spheres have isomorphic joins with the plain sphere of a stratum. -/
theorem equivalent_joinSphere (e : Equivalent R S) (o : ℤˣ) :
    Equivalent (joinSphere c x o R) (joinSphere c x o S) := by
  obtain ⟨e⟩ := e
  obtain ⟨T, g, g', C, H, H'⟩ := e.exists_linearCharts
  exact equivalence_equivalent.trans
    (equivalence_equivalent.symm (equivalent_joinSphere_of_chart H o))
    (equivalent_joinSphere_of_chart H' o)

end DefectTQFT.DefectDataSanity

end
