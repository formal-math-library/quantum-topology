/-
The two 4-simplices on a tetrahedron of an oriented triangulation of dimension four.
-/
import Canon.Lemmas.CraneYetter.Balance

/-!
# The roles of a tetrahedron in the 4-simplices on it

In the sum over the states of the Crane–Yetter–Kauffman invariant the coupon of a tetrahedron
`τ` in the network of a 4-simplex `ξ` carries the basis vector of the state when `ξ` induces
on `τ` the orientation of its vertex order (the faces `ξ̂₄`, `ξ̂₂`, `ξ̂₀` of a positive `ξ`,
the faces `ξ̂₁`, `ξ̂₃` of a negative one) and its dual vector otherwise.

* `CraneYetter.IsFaceOf`, `CraneYetter.IsBasisFace`, `CraneYetter.IsDualFace`: the tetrahedron
  is a face of the 4-simplex; it is a face that carries a basis vector; a dual vector.
* `CraneYetter.forall_not_isFaceOf_or_exists_isBasisFace_isDualFace`: in an oriented
  triangulation in which no tetrahedron lies on more than two 4-simplices, a tetrahedron lies
  on none, or on exactly two, and then it carries a basis vector in one and a dual vector in
  the other: the signed sum of the 4-simplices is a cycle.
-/

namespace CraneYetter

open PreAbstractSimplicialComplex

section Roles

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The ordered tetrahedron `τ` is one of the five faces of the ordered 4-simplex `ξ`. -/
def IsFaceOf (τ : K.OrdTetrahedron) (ξ : K.OrdFourSimplex) : Prop :=
  ξ.face0 = τ ∨ ξ.face1 = τ ∨ ξ.face2 = τ ∨ ξ.face3 = τ ∨ ξ.face4 = τ

/-- The ordered tetrahedron `τ` is a face of the ordered 4-simplex `ξ` on which `ξ`, taken as
positive when `positive` holds and as negative otherwise, induces the orientation of the
vertex order: one of the faces `ξ̂₄`, `ξ̂₂`, `ξ̂₀` of a positive 4-simplex, or one of the
faces `ξ̂₁`, `ξ̂₃` of a negative one. -/
def IsBasisFace (positive : Prop) (τ : K.OrdTetrahedron) (ξ : K.OrdFourSimplex) : Prop :=
  (positive ∧ (ξ.face4 = τ ∨ ξ.face2 = τ ∨ ξ.face0 = τ)) ∨
    (¬ positive ∧ (ξ.face1 = τ ∨ ξ.face3 = τ))

/-- The ordered tetrahedron `τ` is a face of the ordered 4-simplex `ξ` on which `ξ`, taken as
positive when `positive` holds and as negative otherwise, induces the orientation opposite
to the vertex order: one of the faces `ξ̂₃`, `ξ̂₁` of a positive 4-simplex, or one of the
faces `ξ̂₀`, `ξ̂₂`, `ξ̂₄` of a negative one. -/
def IsDualFace (positive : Prop) (τ : K.OrdTetrahedron) (ξ : K.OrdFourSimplex) : Prop :=
  (positive ∧ (ξ.face3 = τ ∨ ξ.face1 = τ)) ∨
    (¬ positive ∧ (ξ.face0 = τ ∨ ξ.face2 = τ ∨ ξ.face4 = τ))

end Roles

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Removing two different vertices of a simplex leaves two different faces. -/
theorem eq_of_erase_vertex_eq {d : ℕ} (s : T.Simplex d) {i j : Fin (d + 1)}
    (h : s.1.erase (s.vertex i) = s.1.erase (s.vertex j)) : i = j := by
  by_contra hij
  have hi : s.vertex i ∈ s.1.erase (s.vertex j) :=
    Finset.mem_erase.2 ⟨fun h' => hij (s.vertex.injective h'), Finset.orderEmbOfFin_mem _ _ _⟩
  rw [← h] at hi
  exact Finset.notMem_erase _ _ hi

/-- The ordered tetrahedron of `t` is a face of the ordered 4-simplex of `s` exactly when `t`
is one of the five faces of `s`. -/
theorem isFaceOf_ordFourSimplexEquiv_iff (t : T.Simplex 3) (s : T.Simplex 4) :
    IsFaceOf (ordTetrahedronEquiv t) (ordFourSimplexEquiv s) ↔ ∃ i, s.face i = t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
  unfold IsFaceOf
  rw [h0, h1, h2, h3, h4]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro (h | h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))

/-- The ordered 4-simplex of `s` is positive, in the sense used for the roles of its faces,
exactly when `s` has sign `1`. -/
theorem exists_vertex_eq_toFun_and_sign_iff (oT : T.Orientation 4) (s : T.Simplex 4) :
    (∃ s' : T.Simplex 4, (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧
      oT.sign s' = 1) ↔ oT.sign s = 1 :=
  ordFourSimplexEquiv_mem_iff oT
    {ξ | ∃ s' : T.Simplex 4, (∀ i, s'.vertex i = ξ.toFun i) ∧ oT.sign s' = 1}
    (fun _ => Iff.rfl) s

/-- If `t` is the `i`-th face of `s` and `(-1) ^ i * sign s = 1`, the ordered 4-simplex of `s`
induces on the ordered tetrahedron of `t` the orientation of the vertex order. -/
theorem isBasisFace_ordFourSimplexEquiv (oT : T.Orientation 4) (t : T.Simplex 3)
    (s : T.Simplex 4) (i : Fin 5) (hi : s.face i = t)
    (hw : (-1 : ℤ) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ) = 1) :
    IsBasisFace (∃ s' : T.Simplex 4, (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧
      oT.sign s' = 1) (ordTetrahedronEquiv t) (ordFourSimplexEquiv s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
  unfold IsBasisFace
  rw [exists_vertex_eq_toFun_and_sign_iff, h0, h1, h2, h3, h4]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases Int.units_eq_one_or (oT.sign s) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [h] at hw
    fin_cases i
    · exact Or.inr (Or.inr hi)
    · exact absurd hw (by decide)
    · exact Or.inr (Or.inl hi)
    · exact absurd hw (by decide)
    · exact Or.inl hi
  · refine Or.inr ⟨by rw [h]; decide, ?_⟩
    rw [h] at hw
    fin_cases i
    · exact absurd hw (by decide)
    · exact Or.inl hi
    · exact absurd hw (by decide)
    · exact Or.inr hi
    · exact absurd hw (by decide)

/-- If `t` is the `i`-th face of `s` and `(-1) ^ i * sign s = -1`, the ordered 4-simplex of
`s` induces on the ordered tetrahedron of `t` the orientation opposite to the vertex order. -/
theorem isDualFace_ordFourSimplexEquiv (oT : T.Orientation 4) (t : T.Simplex 3)
    (s : T.Simplex 4) (i : Fin 5) (hi : s.face i = t)
    (hw : (-1 : ℤ) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ) = -1) :
    IsDualFace (∃ s' : T.Simplex 4, (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧
      oT.sign s' = 1) (ordTetrahedronEquiv t) (ordFourSimplexEquiv s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := face_ordFourSimplexEquiv s
  unfold IsDualFace
  rw [exists_vertex_eq_toFun_and_sign_iff, h0, h1, h2, h3, h4]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases Int.units_eq_one_or (oT.sign s) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [h] at hw
    fin_cases i
    · exact absurd hw (by decide)
    · exact Or.inr hi
    · exact absurd hw (by decide)
    · exact Or.inl hi
    · exact absurd hw (by decide)
  · refine Or.inr ⟨by rw [h]; decide, ?_⟩
    rw [h] at hw
    fin_cases i
    · exact Or.inl hi
    · exact absurd hw (by decide)
    · exact Or.inr (Or.inl hi)
    · exact absurd hw (by decide)
    · exact Or.inr (Or.inr hi)

/-- In an oriented triangulation of dimension four in which no tetrahedron lies on more than
two 4-simplices, a tetrahedron `τ` lies on no 4-simplex, or on exactly two, `ξ₁` and `ξ₂`,
and then `ξ₁` induces on `τ` the orientation of the vertex order and `ξ₂` the opposite one:
the signed sum of the 4-simplices is a cycle. -/
theorem forall_not_isFaceOf_or_exists_isBasisFace_isDualFace (oT : T.Orientation 4)
    (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    (∀ ξ, ¬ IsFaceOf τ ξ) ∨
      ∃ ξ₁ ξ₂ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex, ξ₁ ≠ ξ₂ ∧
        IsBasisFace (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ₁.toFun i) ∧ oT.sign t = 1) τ ξ₁ ∧
        IsDualFace (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ₂.toFun i) ∧ oT.sign t = 1) τ ξ₂ ∧
        ∀ ξ, ξ ≠ ξ₁ → ξ ≠ ξ₂ → ¬ IsFaceOf τ ξ := by
  classical
  obtain ⟨t, rfl⟩ := ordTetrahedronEquiv.surjective τ
  -- the coefficient of `t` in the boundary of `sign s • s`
  set w : T.Simplex 4 → ℤ := fun s => ∑ i : Fin 5,
    if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ) else 0 with hw
  have hsum : ∑ s : T.Simplex 4, w s = 0 := by
    have h0 := oT.boundary_eq_zero t.1 t.2.1
    rwa [finsum_eq_sum_of_fintype] at h0
  have hw1 : ∀ (s : T.Simplex 4) (i : Fin 5), s.face i = t →
      w s = (-1) ^ (i : ℕ) * ((oT.sign s : ℤˣ) : ℤ) := by
    intro s i hi
    have hi' : s.1.erase (s.vertex i) = t.1 := congrArg Subtype.val hi
    simp only [hw]
    rw [Finset.sum_eq_single i, if_pos hi']
    · intro j _ hji
      exact if_neg fun hj => hji (eq_of_erase_vertex_eq s (hj.trans hi'.symm))
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hw0 : ∀ s : T.Simplex 4, (∀ i, s.face i ≠ t) → w s = 0 := fun s hs =>
    Finset.sum_eq_zero fun i _ => if_neg fun h => hs i (Subtype.ext h)
  -- the 4-simplices on `t`
  set F : Finset (T.Simplex 4) := Finset.univ.filter fun s => ∃ i, s.face i = t with hF
  have hmemF : ∀ s : T.Simplex 4, s ∈ F ↔ ∃ i, s.face i = t := fun s => by simp [hF]
  have hFcard : F.card ≤ 2 := by
    refine le_trans ?_ (h2 t)
    rw [Nat.subtype_card (Finset.univ.filter fun s : T.Simplex 4 => t.1 ⊆ s.1) (by simp)]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨i, hi⟩ := (hmemF s).1 hs
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← hi]
    exact Finset.erase_subset _ _
  have hsumF : ∑ s ∈ F, w s = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs =>
      hw0 s fun i hi => hs ((hmemF s).2 ⟨i, hi⟩)
  have hunit : ∀ s ∈ F, w s = 1 ∨ w s = -1 := by
    intro s hs
    obtain ⟨i, hi⟩ := (hmemF s).1 hs
    rw [hw1 s i hi]
    rcases Int.units_eq_one_or (oT.sign s) with h | h <;>
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with h' | h' <;> rw [h, h'] <;> simp
  have hface : ∀ s : T.Simplex 4,
      IsFaceOf (ordTetrahedronEquiv t) (ordFourSimplexEquiv s) ↔ s ∈ F := fun s =>
    (isFaceOf_ordFourSimplexEquiv_iff t s).trans (hmemF s).symm
  -- two 4-simplices on `t` with opposite coefficients
  have key : ∀ a b : T.Simplex 4, a ≠ b → F = {a, b} → w a = 1 → w b = -1 →
      ∃ ξ₁ ξ₂ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex, ξ₁ ≠ ξ₂ ∧
        IsBasisFace (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ₁.toFun i) ∧ oT.sign t = 1)
          (ordTetrahedronEquiv t) ξ₁ ∧
        IsDualFace (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ₂.toFun i) ∧ oT.sign t = 1)
          (ordTetrahedronEquiv t) ξ₂ ∧
        ∀ ξ, ξ ≠ ξ₁ → ξ ≠ ξ₂ → ¬ IsFaceOf (ordTetrahedronEquiv t) ξ := by
    intro a b hab hFab ha hb
    obtain ⟨i, hi⟩ := (hmemF a).1 (hFab ▸ Finset.mem_insert_self a {b})
    obtain ⟨j, hj⟩ := (hmemF b).1
      (hFab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    refine ⟨ordFourSimplexEquiv a, ordFourSimplexEquiv b,
      fun h => hab (ordFourSimplexEquiv.injective h),
      isBasisFace_ordFourSimplexEquiv oT t a i hi ((hw1 a i hi).symm.trans ha),
      isDualFace_ordFourSimplexEquiv oT t b j hj ((hw1 b j hj).symm.trans hb), ?_⟩
    intro ξ h1 h2' hξ
    obtain ⟨s, rfl⟩ := ordFourSimplexEquiv.surjective ξ
    have hs : s ∈ F := (hface s).1 hξ
    rw [hFab, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact h1 rfl
    · exact h2' rfl
  have hcases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases hcases with h0 | h1 | h2'
  · refine Or.inl fun ξ hξ => ?_
    obtain ⟨s, rfl⟩ := ordFourSimplexEquiv.surjective ξ
    have hs : s ∈ F := (hface s).1 hξ
    rw [Finset.card_eq_zero.1 h0] at hs
    exact absurd hs (Finset.notMem_empty s)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha, Finset.sum_singleton] at hsumF
    rcases hunit a (ha ▸ Finset.mem_singleton_self a) with h | h <;> rw [hsumF] at h <;>
      exact absurd h (by decide)
  · obtain ⟨a, b, hab, hFab⟩ := Finset.card_eq_two.1 h2'
    rw [hFab, Finset.sum_pair hab] at hsumF
    have ha := hunit a (hFab ▸ Finset.mem_insert_self a {b})
    have hb := hunit b (hFab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb] at hsumF
      exact absurd hsumF (by decide)
    · exact Or.inr (key a b hab hFab ha hb)
    · obtain ⟨ξ₁, ξ₂, h⟩ := key b a hab.symm (hFab.trans (Finset.pair_comm a b)) hb ha
      exact Or.inr ⟨ξ₁, ξ₂, h⟩
    · rw [ha, hb] at hsumF
      exact absurd hsumF (by decide)

end CraneYetter
