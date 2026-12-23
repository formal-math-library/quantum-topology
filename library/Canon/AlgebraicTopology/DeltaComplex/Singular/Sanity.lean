import Canon.AlgebraicTopology.DeltaComplex.Singular

universe u

open Set Topology RelCWComplex CategoryTheory

namespace Topology.SingularSanity

/-- Every subset of a subsingleton space is open. -/
theorem isOpen_of_subsingleton' {Y : Type*} [TopologicalSpace Y] [Subsingleton Y]
    (S : Set Y) : IsOpen S := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · simp [eq_univ_of_forall fun y ↦ (Subsingleton.elim x y ▸ hx : y ∈ S)]

/-- `Δ⁰` is a point. -/
instance subsingletonStdSimplexZero : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))

/-- The vertex of `Δ⁰` lies in the open `0`-simplex. -/
theorem vertex_zero_pos : ∀ i : Fin (0 + 1), 0 < (stdSimplex.vertex (S := ℝ) 0) i := by
  rintro ⟨_ | k, hk⟩
  · simp
  · omega

/-- Coordinates of a face map `Δ¹ → Δ²`. -/
theorem face_coord (i j : Fin 3) (s : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map (Fin.succAbove i) s j =
      (if i.succAbove 0 = j then s 0 else 0) + (if i.succAbove 1 = j then s 1 else 0) := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]

/-- A point of `Δ¹` is determined by its second coordinate. -/
theorem stdSimplex_two_ext (a b : stdSimplex ℝ (Fin 2)) (h : a 1 = b 1) : a = b := by
  have ha := stdSimplex.add_eq_one a
  have hb := stdSimplex.add_eq_one b
  refine stdSimplex.ext (funext fun i ↦ ?_)
  fin_cases i
  · change a 0 = b 0; linarith
  · exact h

/-- The point `(a, b)` of `Δ¹`. -/
def pt1 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : stdSimplex ℝ (Fin 2) :=
  ⟨![a, b], Fin.forall_fin_two.2 ⟨ha, hb⟩, by simp [Fin.sum_univ_two, h]⟩

/-- `Δ² → ℝ²`, `t ↦ (t₁ t₂, t₂)`: injective on the open simplex, collapsing `[e₀, e₁]`. -/
def bigonMap (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ := (t 1 * t 2, t 2)

/-- The bigon, the image of `bigonMap`. -/
abbrev Bigon : Type := Set.range bigonMap

/-- The characteristic map `Δ² → Bigon` of the `2`-simplex. -/
def bigonCell : C(stdSimplex ℝ (Fin 3), Bigon) :=
  ⟨fun t ↦ ⟨bigonMap t, t, rfl⟩, by
    have h : ∀ i : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) ↦ t i :=
      fun i ↦ (continuous_apply i).comp continuous_subtype_val
    exact (((h 1).mul (h 2)).prodMk (h 2)).subtype_mk _⟩

/-- The simplices of the bigon: two vertices, two edges, one `2`-simplex. -/
def bigonSimplex : ℕ → Type
  | 0 => Bool
  | 1 => Bool
  | 2 => Unit
  | _ + 3 => Empty

/-- Characteristic maps of the bigon: vertices `(0, 0)`, `(0, 1)`; edges `σ ∘ δ₀`, `σ ∘ δ₁`. -/
noncomputable def bigonCharMap : ∀ n, bigonSimplex n → C(stdSimplex ℝ (Fin (n + 1)), Bigon)
  | 0, b => ContinuousMap.const _ (bigonCell (stdSimplex.vertex (cond (b : Bool) 2 0)))
  | 1, b => bigonCell.comp
      ⟨stdSimplex.map (Fin.succAbove (cond (b : Bool) 0 1 : Fin 3)), stdSimplex.continuous_map _⟩
  | 2, _ => bigonCell
  | _ + 3, e => (e : Empty).elim

theorem bigonMap_vertex (j : Fin 3) :
    bigonMap (stdSimplex.vertex j) = (0, if j = 2 then 1 else 0) := by
  fin_cases j <;> simp [bigonMap]

theorem bigonMap_face0 (s : stdSimplex ℝ (Fin 2)) :
    bigonMap (stdSimplex.map (Fin.succAbove 0) s) = (s 0 * s 1, s 1) := by
  simp only [bigonMap, face_coord]
  simp (config := { decide := true })

theorem bigonMap_face1 (s : stdSimplex ℝ (Fin 2)) :
    bigonMap (stdSimplex.map (Fin.succAbove 1) s) = (0, s 1) := by
  simp only [bigonMap, face_coord]
  simp (config := { decide := true })

theorem bigonMap_face2 (s : stdSimplex ℝ (Fin 2)) :
    bigonMap (stdSimplex.map (Fin.succAbove 2) s) = (0, 0) := by
  simp only [bigonMap, face_coord]
  simp (config := { decide := true })

/-- Which open simplex of the bigon a point of `ℝ²` lies in. -/
noncomputable def bigonCls (v : ℝ × ℝ) : Σ n, bigonSimplex n :=
  if v.2 = 0 then ⟨0, (false : Bool)⟩ else if v.2 = 1 then ⟨0, (true : Bool)⟩
  else if v.1 = 0 then ⟨1, (false : Bool)⟩ else if v.1 = v.2 * (1 - v.2) then ⟨1, (true : Bool)⟩
  else ⟨2, ()⟩

theorem sum3 (t : stdSimplex ℝ (Fin 3)) : t 0 + t 1 + t 2 = 1 := by
  have := stdSimplex.sum_eq_one t
  rwa [Fin.sum_univ_three] at this

theorem bigonCls_edge (b : Bool) (s : stdSimplex ℝ (Fin 2)) (hs : ∀ i, 0 < s i) :
    bigonCls (bigonMap (stdSimplex.map (Fin.succAbove (cond b 0 1 : Fin 3)) s)) = ⟨1, b⟩ := by
  have h0 : 0 < s 0 := hs 0
  have h1 : 0 < s 1 := hs 1
  have hsum := stdSimplex.add_eq_one s
  cases b
  · rw [show (cond false 0 1 : Fin 3) = 1 from rfl, bigonMap_face1, bigonCls,
      if_neg h1.ne', if_neg (by linarith), if_pos rfl]
  · rw [show (cond true 0 1 : Fin 3) = 0 from rfl, bigonMap_face0, bigonCls,
      if_neg h1.ne', if_neg (by linarith), if_neg (by positivity), if_pos (by
        dsimp only
        rw [show s 0 = 1 - s 1 by linarith]
        ring)]

theorem bigonCls_cell (t : stdSimplex ℝ (Fin 3)) (ht : ∀ i, 0 < t i) :
    bigonCls (bigonMap t) = ⟨2, ()⟩ := by
  have h0 : 0 < t 0 := ht 0
  have h1 : 0 < t 1 := ht 1
  have h2 : 0 < t 2 := ht 2
  have hsum := sum3 t
  have key : t 2 * (1 - t 2) - t 1 * t 2 = t 2 * t 0 := by
    rw [← hsum]; ring
  rw [bigonMap, bigonCls, if_neg h2.ne', if_neg (by linarith), if_neg (by positivity),
    if_neg (by intro h; linarith [mul_pos h2 h0])]

theorem bigonCls_mem (p : Σ n, bigonSimplex n) (x : Bigon)
    (hx : x ∈ bigonCharMap p.1 p.2 '' {t | ∀ i, 0 < t i}) : bigonCls x.1 = p := by
  obtain ⟨n, a⟩ := p
  obtain ⟨s, hs, rfl⟩ := hx
  match n, a, s, hs with
  | 0, b, s, _ =>
    change bigonCls (bigonMap (stdSimplex.vertex (cond (b : Bool) 2 0))) = ⟨0, b⟩
    cases (b : Bool) <;> simp [bigonMap_vertex, bigonCls]
  | 1, b, s, hs => exact bigonCls_edge b s hs
  | 2, _, t, ht => exact bigonCls_cell t ht
  | n + 3, e, _, _ => exact (e : Empty).elim

theorem bigon_existsUnique (x : Bigon) :
    ∃! p : Σ n, bigonSimplex n, x ∈ bigonCharMap p.1 p.2 '' {t | ∀ i, 0 < t i} := by
  suffices h : ∃ p : Σ n, bigonSimplex n, x ∈ bigonCharMap p.1 p.2 '' {t | ∀ i, 0 < t i} by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp, fun q hq ↦ (bigonCls_mem q x hq).symm.trans (bigonCls_mem p x hp)⟩
  obtain ⟨_, t, rfl⟩ := x
  have h0 := stdSimplex.zero_le t 0
  have h1 := stdSimplex.zero_le t 1
  have h2 := stdSimplex.zero_le t 2
  have hsum := sum3 t
  by_cases e2 : t 2 = 0
  · refine ⟨⟨0, (false : Bool)⟩, stdSimplex.vertex 0, vertex_zero_pos, Subtype.ext ?_⟩
    change bigonMap (stdSimplex.vertex 0) = bigonMap t
    rw [bigonMap_vertex, bigonMap, e2]; simp
  by_cases e2' : t 2 = 1
  · refine ⟨⟨0, (true : Bool)⟩, stdSimplex.vertex 0, vertex_zero_pos, Subtype.ext ?_⟩
    change bigonMap (stdSimplex.vertex 2) = bigonMap t
    have : t 1 = 0 := by linarith
    rw [bigonMap_vertex, bigonMap, e2', this]; simp
  have p2 : 0 < t 2 := lt_of_le_of_ne h2 (Ne.symm e2)
  by_cases e1 : t 1 = 0
  · refine ⟨⟨1, (false : Bool)⟩, pt1 (t 0) (t 2) h0 h2 (by linarith),
      Fin.forall_fin_two.2 ⟨show 0 < t 0 by
        rcases h0.lt_or_eq with h | h
        · exact h
        · exact absurd (by linarith : t 2 = 1) e2', p2⟩, Subtype.ext ?_⟩
    change bigonMap (stdSimplex.map (Fin.succAbove 1) (pt1 (t 0) (t 2) h0 h2 _)) = bigonMap t
    rw [bigonMap_face1]
    show (0, t 2) = (t 1 * t 2, t 2)
    rw [e1, zero_mul]
  by_cases e0 : t 0 = 0
  · refine ⟨⟨1, (true : Bool)⟩, pt1 (t 1) (t 2) h1 h2 (by linarith),
      Fin.forall_fin_two.2 ⟨lt_of_le_of_ne h1 (Ne.symm e1), p2⟩, Subtype.ext ?_⟩
    change bigonMap (stdSimplex.map (Fin.succAbove 0) (pt1 (t 1) (t 2) h1 h2 _)) = bigonMap t
    rw [bigonMap_face0]; rfl
  refine ⟨⟨2, ()⟩, t, fun i ↦ ?_, rfl⟩
  fin_cases i
  exacts [lt_of_le_of_ne h0 (Ne.symm e0), lt_of_le_of_ne h1 (Ne.symm e1), p2]

theorem bigonCell_injOn : InjOn bigonCell {t : stdSimplex ℝ (Fin 3) | ∀ i, 0 < t i} := by
  intro a ha a' _ h
  have h' : bigonMap a = bigonMap a' := congrArg Subtype.val h
  simp only [bigonMap, Prod.mk.injEq] at h'
  obtain ⟨h12, h2⟩ := h'
  have h2' : a' 2 ≠ 0 := by rw [← h2]; exact (ha 2).ne'
  have h1 : a 1 = a' 1 := by
    rw [h2] at h12
    exact mul_right_cancel₀ h2' h12
  have hs := sum3 a
  have hs' := sum3 a'
  refine stdSimplex.ext (funext fun i ↦ ?_)
  fin_cases i
  · change a 0 = a' 0; linarith
  · exact h1
  · exact h2

theorem bigon_injOn (n : ℕ) (α : bigonSimplex n) :
    InjOn (bigonCharMap n α) {t | ∀ i, 0 < t i} := by
  match n, α with
  | 0, _ => exact fun a _ b _ _ ↦ Subsingleton.elim a b
  | 1, b =>
    intro a _ a' _ h
    have h' := congrArg (fun x : Bigon ↦ x.1.2) h
    change (bigonMap (stdSimplex.map (Fin.succAbove (cond (b : Bool) 0 1 : Fin 3)) a)).2 =
      (bigonMap (stdSimplex.map (Fin.succAbove (cond (b : Bool) 0 1 : Fin 3)) a')).2 at h'
    refine stdSimplex_two_ext a a' ?_
    cases (b : Bool)
    · rwa [show (cond false 0 1 : Fin 3) = 1 from rfl, bigonMap_face1, bigonMap_face1] at h'
    · rwa [show (cond true 0 1 : Fin 3) = 0 from rfl, bigonMap_face0, bigonMap_face0] at h'
  | 2, _ => exact bigonCell_injOn
  | n + 3, e => exact (e : Empty).elim

theorem bigon_isOpen_iff (A : Set Bigon) :
    IsOpen A ↔ ∀ n (α : bigonSimplex n), IsOpen (bigonCharMap n α ⁻¹' A) := by
  refine ⟨fun hA n α ↦ hA.preimage (bigonCharMap n α).continuous, fun h ↦ ?_⟩
  have h2 : IsOpen (bigonCell ⁻¹' A) := h 2 ()
  have hsurj : Function.Surjective bigonCell := fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩
  have hc := bigonCell.continuous.isClosedMap _ h2.isClosed_compl
  rw [← preimage_compl, image_preimage_eq _ hsurj] at hc
  exact isClosed_compl_iff.1 hc

/-- The bigon as an sΔ-complex (Hatcher, Appendix, p. 535): two vertices, two edges and one
`2`-simplex whose face `[e₀, e₁]` collapses onto a vertex. The genuine sΔ-complex of this file. -/
noncomputable def bigonComplex : SDeltaComplexStructure Bigon where
  simplex := bigonSimplex
  charMap := bigonCharMap
  injOn_charMap := bigon_injOn
  existsUnique_mem := bigon_existsUnique
  isOpen_iff := bigon_isOpen_iff
  face_eq n α i := by
    match n, α with
    | 0, b =>
      refine ⟨0, decide (Fin.succAbove (cond (b : Bool) 0 1 : Fin 3) (Fin.succAbove i 0) = 2),
        id, monotone_id, Function.surjective_id, fun t ↦ Subtype.ext ?_⟩
      rw [Subsingleton.elim t (stdSimplex.vertex 0)]
      change bigonMap (stdSimplex.map (Fin.succAbove (cond (b : Bool) 0 1 : Fin 3))
          (stdSimplex.map (Fin.succAbove i) (stdSimplex.vertex 0))) =
        bigonMap (stdSimplex.vertex (cond (decide (Fin.succAbove (cond (b : Bool) 0 1 : Fin 3)
          (Fin.succAbove i 0) = 2)) 2 0))
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex, bigonMap_vertex, bigonMap_vertex]
      generalize Fin.succAbove (cond (b : Bool) 0 1 : Fin 3) (Fin.succAbove i 0) = j
      by_cases hj : j = 2 <;> simp [hj]
    | 1, _ =>
      by_cases hi : i = 2
      · subst hi
        refine ⟨0, (false : Bool), fun _ ↦ 0, monotone_const,
          fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩, fun t ↦ Subtype.ext ?_⟩
        change bigonMap (stdSimplex.map (Fin.succAbove 2) t) = bigonMap (stdSimplex.vertex 0)
        rw [bigonMap_face2, bigonMap_vertex]; simp
      · rcases (by decide : ∀ j : Fin 3, ¬ j = 2 → j = 0 ∨ j = 1) i hi with rfl | rfl
        · exact ⟨1, (true : Bool), id, monotone_id, Function.surjective_id,
            fun t ↦ by rw [stdSimplex.map_id_apply]; rfl⟩
        · exact ⟨1, (false : Bool), id, monotone_id, Function.surjective_id,
            fun t ↦ by rw [stdSimplex.map_id_apply]; rfl⟩
    | n + 2, e => exact (e : Empty).elim

/-- There is an sΔ-complex (the bigon) with a `2`-simplex `τ` whose face `[e₀, e₁]` is the
characteristic map of no `1`-simplex: it collapses onto a vertex. So sΔ-complexes are more general
than Δ-complexes.
Catalogue: ht-def-singular-complex-s-complex. -/
theorem exists_degenerate_face :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : SDeltaComplexStructure X) (τ : K.simplex 2),
      ∀ e : K.simplex 1,
        ¬ ∀ t, K.charMap 2 τ (stdSimplex.map (Fin.succAbove 2) t) = K.charMap 1 e t := by
  refine ⟨Bigon, inferInstance, bigonComplex, (), fun e h ↦ ?_⟩
  · have h' := congrArg (fun x : Bigon ↦ x.1.2) (h (stdSimplex.vertex 1))
    change (bigonMap (stdSimplex.map (Fin.succAbove 2) (stdSimplex.vertex 1))).2 =
      (bigonMap (stdSimplex.map (Fin.succAbove (cond (e : Bool) 0 1 : Fin 3))
        (stdSimplex.vertex 1))).2 at h'
    rw [bigonMap_face2, stdSimplex.map_vertex, bigonMap_vertex] at h'
    cases (e : Bool) <;> simp at h'

/-- In an sΔ-complex each face of a `1`-simplex is the characteristic map of a `0`-simplex: the
endpoints of an edge are vertices (a linear surjection out of `Δ⁰` has target `Δ⁰`).
Catalogue: ht-def-singular-complex-s-complex. -/
theorem face_of_edge {X : Type u} [TopologicalSpace X] (K : SDeltaComplexStructure X)
    (α : K.simplex 1) (i : Fin 2) :
    ∃ β : K.simplex 0, ∀ t,
      K.charMap 1 α (stdSimplex.map (Fin.succAbove i) t) = K.charMap 0 β t := by
  obtain ⟨k, β, q, -, hs, h⟩ := K.face_eq 0 α i
  obtain rfl : k = 0 := by
    have := Fintype.card_le_of_surjective q hs
    simp only [Fintype.card_fin] at this
    omega
  exact ⟨β, fun t ↦ by rw [h, Subsingleton.elim (stdSimplex.map q t) t]⟩

/-- In an sΔ-complex the face `[v₀, v₁]` of a `2`-simplex `τ` either collapses (`v₀` and `v₁`
are the same point) or is a `1`-simplex with the same initial and final vertex as in `τ`: faces
keep the vertex order.
Catalogue: ht-def-singular-complex-s-complex. -/
theorem edge_of_two_simplex {X : Type u} [TopologicalSpace X] (K : SDeltaComplexStructure X)
    (τ : K.simplex 2) :
    K.charMap 2 τ (stdSimplex.vertex 0) = K.charMap 2 τ (stdSimplex.vertex 1) ∨
      ∃ e : K.simplex 1,
        K.charMap 1 e (stdSimplex.vertex 0) = K.charMap 2 τ (stdSimplex.vertex 0) ∧
          K.charMap 1 e (stdSimplex.vertex 1) = K.charMap 2 τ (stdSimplex.vertex 1) := by
  obtain ⟨k, β, q, hm, hs, h⟩ := K.face_eq 1 τ 2
  have h0 : K.charMap 2 τ (stdSimplex.vertex 0) = K.charMap k β (stdSimplex.vertex (q 0)) := by
    rw [← stdSimplex.map_vertex q, ← h, stdSimplex.map_vertex]; rfl
  have h1 : K.charMap 2 τ (stdSimplex.vertex 1) = K.charMap k β (stdSimplex.vertex (q 1)) := by
    rw [← stdSimplex.map_vertex q, ← h, stdSimplex.map_vertex]; rfl
  have hk : k + 1 ≤ 1 + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective q hs
  rcases k with _ | k
  · left
    rw [h0, h1, Subsingleton.elim (α := Fin 1) (q 0) (q 1)]
  · obtain rfl : k = 0 := by omega
    right
    have hq0 : q 0 = 0 := by
      obtain ⟨j, hj⟩ := hs 0
      have := hm (Fin.zero_le j)
      rw [hj] at this
      exact le_antisymm this (Fin.zero_le _)
    have hq1 : q 1 = 1 := by
      obtain ⟨j, hj⟩ := hs 1
      have hj1 : j ≤ 1 := Fin.le_last j
      have := hm hj1
      rw [hj] at this
      exact le_antisymm (Fin.le_last (q 1)) this
    exact ⟨β, by rw [h0, hq0], by rw [h1, hq1]⟩

/-- The simplices of `Δ¹`: two vertices, one edge. -/
def deltaOneSimplex : ℕ → Type
  | 0 => Fin 2
  | 1 => Unit
  | _ + 2 => Empty

/-- The characteristic maps of `Δ¹`: the vertices and the identity. -/
noncomputable def deltaOneCharMap :
    ∀ n, deltaOneSimplex n → C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin 2))
  | 0, k => ContinuousMap.const _ (stdSimplex.vertex (k : Fin 2))
  | 1, _ => ContinuousMap.id _
  | _ + 2, α => Empty.elim α

theorem deltaOne_mem_zero (x : stdSimplex ℝ (Fin 2)) (k : Fin 2) :
    x ∈ deltaOneCharMap 0 k '' {t | ∀ i, 0 < t i} ↔ x = stdSimplex.vertex k := by
  constructor
  · rintro ⟨t, -, rfl⟩; rfl
  · rintro rfl; exact ⟨stdSimplex.vertex 0, vertex_zero_pos, rfl⟩

theorem deltaOne_mem_one (x : stdSimplex ℝ (Fin 2)) :
    x ∈ deltaOneCharMap 1 () '' {t | ∀ i, 0 < t i} ↔ 0 < x 0 ∧ 0 < x 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨ht 0, ht 1⟩
  · intro h; exact ⟨x, Fin.forall_fin_two.2 h, rfl⟩

theorem deltaOne_eq_vertex (x : stdSimplex ℝ (Fin 2)) (k : Fin 2) :
    x = stdSimplex.vertex k ↔ x (1 - k) = 0 := by
  have hs := stdSimplex.add_eq_one x
  constructor
  · rintro rfl; fin_cases k <;> simp
  · intro h
    refine stdSimplex.ext (funext fun i ↦ ?_)
    fin_cases k <;> fin_cases i <;> simp_all

/-- `Δ¹` as a Δ-complex: vertices `e₀, e₁` and the edge `[e₀, e₁]`. -/
noncomputable def deltaOne : DeltaComplexStructure (stdSimplex ℝ (Fin 2)) where
  simplex := deltaOneSimplex
  charMap := deltaOneCharMap
  injOn_charMap n α := by
    rcases n with _ | _ | n
    · exact fun a _ b _ _ ↦ Subsingleton.elim a b
    · exact fun a _ b _ h ↦ h
    · exact (α : Empty).elim
  existsUnique_mem x := by
    have hs := stdSimplex.add_eq_one x
    have h0 := stdSimplex.zero_le x 0
    have h1 := stdSimplex.zero_le x 1
    have m0 : ∀ k : Fin 2, x ∈ deltaOneCharMap 0 k '' {t | ∀ i, 0 < t i} ↔ x (1 - k) = 0 :=
      fun k ↦ (deltaOne_mem_zero x k).trans (deltaOne_eq_vertex x k)
    have m1 := deltaOne_mem_one x
    by_cases hx0 : x 0 = 0
    · refine ⟨⟨0, (1 : Fin 2)⟩, (m0 1).2 (by simpa using hx0), ?_⟩
      rintro ⟨_ | _ | n, q⟩ hq
      · change Fin 2 at q
        fin_cases q
        · have := (m0 0).1 hq
          simp only [sub_zero] at this
          linarith
        · rfl
      · change Unit at q
        cases q
        linarith [(m1.1 hq).1]
      · exact (q : Empty).elim
    · by_cases hx1 : x 1 = 0
      · refine ⟨⟨0, (0 : Fin 2)⟩, (m0 0).2 (by simpa using hx1), ?_⟩
        rintro ⟨_ | _ | n, q⟩ hq
        · change Fin 2 at q
          fin_cases q
          · rfl
          · exact absurd ((m0 1).1 hq) (by simpa using hx0)
        · change Unit at q
          cases q
          linarith [(m1.1 hq).2]
        · exact (q : Empty).elim
      · refine ⟨⟨1, ()⟩, m1.2 ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 (Ne.symm hx1)⟩,
          ?_⟩
        rintro ⟨_ | _ | n, q⟩ hq
        · change Fin 2 at q
          fin_cases q
          · exact absurd ((m0 0).1 hq) (by simpa using hx1)
          · exact absurd ((m0 1).1 hq) (by simpa using hx0)
        · rfl
        · exact (q : Empty).elim
  face_eq n α i := by
    rcases n with _ | n
    · refine ⟨(Fin.succAbove i 0 : Fin 2), fun t ↦ ?_⟩
      rw [Subsingleton.elim t (stdSimplex.vertex 0)]
      exact stdSimplex.map_vertex _ _
    · exact (α : Empty).elim
  isOpen_iff A := ⟨fun hA n α ↦ hA.preimage (deltaOneCharMap n α).continuous,
    fun h ↦ h 1 ()⟩

/-- The simplices of the point: one vertex. -/
def pointSimplex : ℕ → Type
  | 0 => Unit
  | _ + 1 => Empty

/-- The point as a Δ-complex with one vertex. -/
noncomputable def pointComplex : DeltaComplexStructure Unit where
  simplex := pointSimplex
  charMap _ _ := ContinuousMap.const _ ()
  injOn_charMap n α := by
    rcases n with _ | n
    · exact fun a _ b _ _ ↦ Subsingleton.elim a b
    · exact (α : Empty).elim
  existsUnique_mem x := by
    refine ⟨⟨0, ()⟩, ⟨stdSimplex.vertex 0, vertex_zero_pos, rfl⟩, ?_⟩
    rintro ⟨_ | n, q⟩ -
    · rfl
    · exact (q : Empty).elim
  face_eq _ α := (α : Empty).elim
  isOpen_iff A := ⟨fun hA _ _ ↦ hA.preimage (ContinuousMap.continuous _),
    fun _ ↦ isOpen_of_subsingleton' A⟩

/-- `Δ¹` with its Δ-complex structure (two vertices, one edge) as an object of the category of
Δ-complexes (Hatcher, §2.3). -/
noncomputable def deltaOneObj : DeltaComplexCat.{0} where
  carrier := stdSimplex ℝ (Fin 2)
  complex := deltaOne

/-- `deltaOneObj` has an endomorphism in `DeltaComplexCat`, its identity. -/
example : Nonempty (deltaOneObj ⟶ deltaOneObj) := ⟨𝟙 _⟩

/-- The flip `Δ¹ → Δ¹` exchanging the two vertices. -/
noncomputable def flipMap : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 2)) :=
  ⟨stdSimplex.map Fin.rev, stdSimplex.continuous_map _⟩

/-- The collapse `Δ¹ → *`. -/
def collapseMap : C(stdSimplex ℝ (Fin 2), Unit) := ContinuousMap.const _ ()

/-- The collapse of the edge `Δ¹` onto a point is a simplicial map: it lowers the dimension of
the edge to `0` through the linear surjection `Δ¹ → Δ⁰`.
Catalogue: ht-def-simplicial-map-between-complexes-allowing-dimension-reducing. -/
theorem collapse_isSimplicialMap :
    deltaOne.toSDeltaComplexStructure.IsSimplicialMap pointComplex.toSDeltaComplexStructure
      collapseMap := by
  intro n α
  rcases n with _ | _ | n
  · exact ⟨0, (), id, monotone_id, Function.surjective_id, fun _ ↦ rfl⟩
  · exact ⟨0, (), fun _ ↦ 0, monotone_const, fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩,
      fun _ ↦ rfl⟩
  · exact (α : Empty).elim

/-- The flip of `Δ¹` is not a simplicial map: it reverses the order of the vertices of the edge.
Catalogue: ht-def-simplicial-map-between-complexes-allowing-dimension-reducing. -/
theorem flip_not_isSimplicialMap :
    ¬ deltaOne.toSDeltaComplexStructure.IsSimplicialMap deltaOne.toSDeltaComplexStructure
      flipMap := by
  intro h
  obtain ⟨k, β, q, hm, hs, hq⟩ := h 1 ()
  have e0 := hq (stdSimplex.vertex 0)
  have e1 := hq (stdSimplex.vertex 1)
  rcases k with _ | _ | k
  · change Fin 2 at β
    change stdSimplex.map Fin.rev (stdSimplex.vertex 0) = stdSimplex.vertex β at e0
    change stdSimplex.map Fin.rev (stdSimplex.vertex 1) = stdSimplex.vertex β at e1
    rw [stdSimplex.map_vertex] at e0 e1
    exact absurd (stdSimplex.vertex_injective (e0.trans e1.symm)) (by decide)
  · have hq0 : q 0 = 0 := by
      obtain ⟨j, hj⟩ := hs 0
      have := hm (Fin.zero_le j)
      rw [hj] at this
      exact le_antisymm this (Fin.zero_le _)
    change stdSimplex.map Fin.rev (stdSimplex.vertex 0) = stdSimplex.map q (stdSimplex.vertex 0)
      at e0
    rw [stdSimplex.map_vertex, stdSimplex.map_vertex, hq0] at e0
    exact absurd (stdSimplex.vertex_injective e0) (by decide)
  · exact (β : Empty).elim

/-- The collapse `Δ¹ → *` is not a Δ map: the edge must go to an edge.
Catalogue: ht-def-map-category-of-complexes. -/
theorem collapse_not_isDeltaMap : ¬ deltaOne.IsDeltaMap pointComplex collapseMap := by
  intro h
  obtain ⟨β, -⟩ := h 1 ()
  exact (β : Empty).elim

/-- The flip of `Δ¹` is not a Δ map: it is the identity on no characteristic map of the edge.
Catalogue: ht-def-map-category-of-complexes. -/
theorem flip_not_isDeltaMap : ¬ deltaOne.IsDeltaMap deltaOne flipMap := by
  intro h
  obtain ⟨β, hβ⟩ := h 1 ()
  have e0 := hβ (stdSimplex.vertex 0)
  change stdSimplex.map Fin.rev (stdSimplex.vertex 0) = stdSimplex.vertex 0 at e0
  rw [stdSimplex.map_vertex] at e0
  exact absurd (stdSimplex.vertex_injective e0) (by decide)

/-- In the category of Δ-complexes there is no morphism from `Δ¹` to the point (unlike in the
category of spaces).
Catalogue: ht-def-map-category-of-complexes. -/
theorem isEmpty_hom_deltaOne_point :
    IsEmpty (({ carrier := stdSimplex ℝ (Fin 2), complex := deltaOne } : DeltaComplexCat) ⟶
      ({ carrier := Unit, complex := pointComplex } : DeltaComplexCat)) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨f, hf⟩ := f
  obtain ⟨β, -⟩ := hf 1 ()
  exact (β : Empty).elim

/-- A Δ map is a simplicial map (with `q` the identity on every simplex).
Catalogue: ht-def-map-category-of-complexes. -/
theorem isSimplicialMap_of_isDeltaMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (K : DeltaComplexStructure X) (L : DeltaComplexStructure Y) (f : C(X, Y))
    (h : K.IsDeltaMap L f) :
    K.toSDeltaComplexStructure.IsSimplicialMap L.toSDeltaComplexStructure f := fun n α ↦
  let ⟨β, hβ⟩ := h n α
  ⟨n, β, id, monotone_id, Function.surjective_id,
    fun t ↦ by rw [stdSimplex.map_id_apply]; exact hβ t⟩

/-- The identity of a CW complex is a CW approximation. -/
theorem isCWApproximation_id (Z : Type u) [TopologicalSpace Z] [CWSpace Z] :
    (ContinuousMap.id Z).IsCWApproximation := by
  refine ⟨⟨fun a b h ↦ ?_, fun b ↦ ?_⟩, fun n z ↦ ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact h
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk b, rfl⟩
  · induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact h
  · exact Quotient.inductionOn b fun b ↦ ⟨Quotient.mk'' b, rfl⟩

/-- A finite CW complex is of finite type.
Catalogue: ht-def-space-of-finite-type. -/
theorem isOfFiniteType_of_finite (X : Type u) [TopologicalSpace X] [CWSpace X]
    [CWComplex.Finite (univ : Set X)] : IsOfFiniteType X :=
  ⟨X, inferInstance, inferInstance, inferInstance, ContinuousMap.id X, isCWApproximation_id X⟩

/-- The empty space is a CW complex (with no cells). -/
instance : CWSpace Empty := {}

/-- The empty space is of finite type.
Catalogue: ht-def-space-of-finite-type. -/
theorem isOfFiniteType_empty : IsOfFiniteType Empty := by
  have h : ∀ n, IsEmpty (cell (univ : Set Empty) n) :=
    fun n ↦ ⟨fun i ↦ (openCell_nonempty n i).some.elim⟩
  have : CWComplex.Finite (univ : Set Empty) :=
    { eventually_isEmpty_cell := Filter.Eventually.of_forall h
      finite_cell := fun n ↦ by have := h n; infer_instance }
  exact isOfFiniteType_of_finite Empty

/-- The discrete space `ℕ` is not of finite type: a CW complex with finitely many `0`-cells has
finitely many path components, while `ℕ` has infinitely many. (It is a `0`-dimensional CW
complex, so finite-dimensionality is not the condition.)
Catalogue: ht-def-space-of-finite-type. -/
theorem not_isOfFiniteType_nat : ¬ IsOfFiniteType ℕ := by
  rintro ⟨Z, _, _, hZ, f, h0, -⟩
  have : Finite (cell (univ : Set Z) 0) := hZ.finite_cell 0
  have key : ∀ n (i : cell (univ : Set Z) n), ∀ x ∈ closedCell n i,
      f x ∈ range fun j : cell (univ : Set Z) 0 ↦ f (RelCWComplex.map 0 j ![]) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i x hx
      rcases n with _ | n
      · rw [closedCell_zero_eq_singleton, mem_singleton_iff] at hx
        exact ⟨i, by rw [hx]⟩
      · have hc : IsPreconnected (closedCell (n + 1) i) :=
          (convex_closedBall (0 : Fin (n + 1) → ℝ) 1).isPreconnected.image _
            (RelCWComplex.continuousOn (n + 1) i)
        obtain ⟨y, hy⟩ := nonempty_cellFrontier (C := (univ : Set Z)) n.succ_ne_zero i
        obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := (univ : Set Z))
          (n + 1) i
        have hy' := hI hy
        simp only [mem_iUnion] at hy'
        obtain ⟨m, hm, j, -, hj⟩ := hy'
        rw [hc.constant f.continuous.continuousOn hx (cellFrontier_subset_closedCell _ _ hy)]
        exact ih m hm j y hj
  have hsurj : Function.Surjective f := fun k ↦ by
    obtain ⟨q, hq⟩ := h0.2 (ZerothHomotopy.mk k)
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective q
    obtain ⟨γ⟩ : Joined (f z) k := Quotient.exact hq
    exact ⟨z, γ.source.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous).trans
      γ.target)⟩
  have hrange : range f ⊆ range fun j : cell (univ : Set Z) 0 ↦ f (RelCWComplex.map 0 j ![]) := by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ ⋃ (n : ℕ) (j : cell (univ : Set Z) n), closedCell n j := by
      rw [CWComplex.union]; trivial
    simp only [mem_iUnion] at hz
    obtain ⟨n, j, hj⟩ := hz
    exact key n j z hj
  rw [hsurj.range_eq] at hrange
  exact infinite_univ ((finite_range _).subset hrange)

end Topology.SingularSanity
