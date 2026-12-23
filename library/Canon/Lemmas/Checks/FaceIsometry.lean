/-
The identifications of a partial gluing are isometries between faces of regular tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing

/-!
# Face pairings by isometries

Schleimer glues regular Euclidean tetrahedra along isometries from a face of the one to a face of
the other.  `PartialGluing` keeps permutations of the labels of the corners instead.  With the
distance of the four barycentric coordinates the standard simplex is a regular tetrahedron, and an
isometry between two of its faces is the same as a permutation of the labels that carries the
corner opposite the one face to the corner opposite the other; what `PartialGluing.Glued`
identifies is a point with its image under this isometry.

## Main results

* `Checks.FaceIsometry.isIsometry_iff_exists_perm`: isometries of faces are permutations.
* `Checks.FaceIsometry.existsUnique_isIsometry`: the isometry of a matched pair of faces.
* `Checks.FaceIsometry.glued_iff`: the points that it identifies.
-/

namespace Checks.FaceIsometry

/-- The face of the standard tetrahedron opposite the corner `a`. -/
abbrev Face (a : Fin 4) : Type :=
  {x : stdSimplex ℝ (Fin 4) // x.1 a = 0}

/-- A map between two faces that preserves the Euclidean distance of the coordinates. -/
def IsIsometry {a b : Fin 4} (φ : Face a → Face b) : Prop :=
  ∀ x x' : Face a, ∑ c, ((φ x).1.1 c - (φ x').1.1 c) ^ 2 = ∑ c, (x.1.1 c - x'.1.1 c) ^ 2

/-- A corner of the face opposite `a`. -/
noncomputable def corner {a c : Fin 4} (h : c ≠ a) : Face a :=
  ⟨⟨Pi.single c 1, single_mem_stdSimplex ℝ c⟩, Pi.single_eq_of_ne h.symm 1⟩

/-- The sum of the squares of the coordinates is at most `1`, and it is `1` only at a corner. -/
theorem sum_sq_le (x : stdSimplex ℝ (Fin 4)) :
    ∑ c, x.1 c ^ 2 ≤ 1 ∧ (∑ c, x.1 c ^ 2 = 1 → ∃ c, x.1 = Pi.single c 1) := by
  have h : ∀ c ∈ Finset.univ, x.1 c ^ 2 ≤ x.1 c := fun c _ => by
    have h1 : x.1 c ≤ 1 := (mem_Icc_of_mem_stdSimplex x.2 c).2
    nlinarith [x.2.1 c]
  refine ⟨(Finset.sum_le_sum h).trans x.2.2.le, fun e => ?_⟩
  have h0 := (Finset.sum_eq_sum_iff_of_le h).1 (e.trans x.2.2.symm)
  obtain ⟨c, hc⟩ : ∃ c, x.1 c ≠ 0 := by
    by_contra! h'
    have := x.2.2
    simp [h'] at this
  have hc1 : x.1 c = 1 := by
    have := h0 c (Finset.mem_univ c)
    rw [sq] at this
    exact mul_right_cancel₀ hc (this.trans (one_mul _).symm)
  refine ⟨c, funext fun d => ?_⟩
  rcases eq_or_ne d c with rfl | hd
  · rw [hc1, Pi.single_eq_same]
  · have h2 := x.2.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hc1] at h2
    rw [Pi.single_eq_of_ne hd]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ => x.2.1 c).1 (by linarith) d
      (Finset.mem_erase.2 ⟨hd, Finset.mem_univ d⟩)

/-- The square of the distance of two points, from the squares of the coordinates. -/
theorem sum_sub_sq (x y : stdSimplex ℝ (Fin 4)) :
    ∑ c, (x.1 c - y.1 c) ^ 2 =
      ∑ c, x.1 c ^ 2 + ∑ c, y.1 c ^ 2 - 2 * ∑ c, x.1 c * y.1 c := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Two points of the tetrahedron at the greatest distance are corners. -/
theorem exists_corner_of_dist {x y : stdSimplex ℝ (Fin 4)}
    (h : ∑ c, (x.1 c - y.1 c) ^ 2 = 2) : ∃ c, x.1 = Pi.single c 1 := by
  rw [sum_sub_sq] at h
  have h0 : 0 ≤ ∑ c, x.1 c * y.1 c :=
    Finset.sum_nonneg fun c _ => mul_nonneg (x.2.1 c) (y.2.1 c)
  exact (sum_sq_le x).2 (by linarith [(sum_sq_le x).1, (sum_sq_le y).1])

/-- The distance of two different corners. -/
theorem dist_corner {c d : Fin 4} (h : c ≠ d) :
    ∑ e, ((Pi.single c 1 : Fin 4 → ℝ) e - (Pi.single d 1 : Fin 4 → ℝ) e) ^ 2 = 2 := by
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, Pi.single_apply] at h ⊢ <;> norm_num

/-- **Isometries between two faces of regular tetrahedra are the permutations of the labels.**  A
map from the face opposite `a` to the face opposite `b` preserves distances exactly when it
permutes the coordinates by a permutation that sends `a` to `b`. -/
theorem isIsometry_iff_exists_perm {a b : Fin 4} (φ : Face a → Face b) :
    IsIsometry φ ↔ ∃ σ : Equiv.Perm (Fin 4), σ a = b ∧ ∀ x c, (φ x).1.1 (σ c) = x.1.1 c := by
  constructor
  · intro h
    have other : ∀ a c : Fin 4, c ≠ a → ∃ e, e ≠ a ∧ c ≠ e := by decide
    have hc : ∀ c : {c // c ≠ a}, ∃ d : {d // d ≠ b}, (φ (corner c.2)).1.1 = Pi.single d.1 1 := by
      intro c
      obtain ⟨e, he, hec⟩ := other a c c.2
      obtain ⟨d, hd⟩ := exists_corner_of_dist ((h (corner c.2) (corner he)).trans (dist_corner hec))
      refine ⟨⟨d, fun hdb => ?_⟩, hd⟩
      have := (φ (corner c.2)).2
      rw [hd, hdb, Pi.single_eq_same] at this
      exact one_ne_zero this
    choose s hs using hc
    have hinj : Function.Injective s := fun c c' hcc => by
      by_contra hne
      have h1 := (h (corner c.2) (corner c'.2)).trans (dist_corner fun e => hne (Subtype.ext e))
      rw [hs, hs, hcc] at h1
      simp at h1
    let f : Fin 4 → Fin 4 := fun c => if hc : c = a then b else s ⟨c, hc⟩
    have hfa : f a = b := dif_pos rfl
    have hfc : ∀ c (hc : c ≠ a), f c = s ⟨c, hc⟩ := fun c hc => dif_neg hc
    have hf : Function.Injective f := fun c c' hcc => by
      by_cases hc : c = a <;> by_cases hc' : c' = a
      · rw [hc, hc']
      · rw [hc, hfa, hfc c' hc'] at hcc
        exact absurd hcc.symm (s ⟨c', hc'⟩).2
      · rw [hc', hfa, hfc c hc] at hcc
        exact absurd hcc (s ⟨c, hc⟩).2
      · rw [hfc c hc, hfc c' hc'] at hcc
        exact congrArg Subtype.val (hinj (Subtype.ext hcc))
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    refine ⟨σ, hfa, fun x => ?_⟩
    let D : ℝ := (∑ c, (φ x).1.1 c ^ 2 - ∑ c, x.1.1 c ^ 2) / 2
    have hD : ∀ c, c ≠ a → (φ x).1.1 (σ c) - x.1.1 c = D := fun c hc => by
      have h1 := h x (corner hc)
      rw [sum_sub_sq, sum_sub_sq, hs ⟨c, hc⟩, ← hfc c hc] at h1
      simp only [corner, Pi.single_apply, ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
      change (φ x).1.1 (f c) - x.1.1 c = (∑ c, (φ x).1.1 c ^ 2 - ∑ c, x.1.1 c ^ 2) / 2
      linarith
    have ha : (φ x).1.1 (σ a) - x.1.1 a = 0 := by
      rw [show σ a = b from hfa, (φ x).2, x.2, sub_zero]
    have hsum : ∑ c, ((φ x).1.1 (σ c) - x.1.1 c) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (φ x).1.1, (φ x).1.2.2, x.1.2.2, sub_self]
    have hD0 : D = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha, zero_add,
        Finset.sum_congr rfl fun c hc => hD c (Finset.ne_of_mem_erase hc), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a)] at hsum
      simpa using hsum
    intro c
    by_cases hc : c = a
    · rw [hc]
      exact sub_eq_zero.1 ha
    · exact sub_eq_zero.1 ((hD c hc).trans hD0)
  · rintro ⟨σ, -, h⟩ x x'
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun c _ => by rw [h, h]

/-- A permutation of the labels gives an isometry between the two faces that it matches, and only
one. -/
theorem existsUnique_isIsometry {a b : Fin 4} {σ : Equiv.Perm (Fin 4)} (h : σ a = b) :
    ∃! φ : Face a → Face b, IsIsometry φ ∧ ∀ x c, (φ x).1.1 (σ c) = x.1.1 c := by
  let φ : Face a → Face b := fun x => ⟨⟨fun c => x.1.1 (σ.symm c), fun c => x.1.2.1 _, by
    rw [Equiv.sum_comp σ.symm x.1.1, x.1.2.2]⟩, by
    rw [← h]
    exact (congrArg x.1.1 (σ.symm_apply_apply a)).trans x.2⟩
  have hφ : ∀ x c, (φ x).1.1 (σ c) = x.1.1 c := fun x c =>
    congrArg x.1.1 (σ.symm_apply_apply c)
  refine ⟨φ, ⟨(isIsometry_iff_exists_perm φ).2 ⟨σ, h, hφ⟩, hφ⟩, fun ψ hψ => ?_⟩
  refine funext fun x => Subtype.ext (Subtype.ext (funext fun c => ?_))
  obtain ⟨d, rfl⟩ := σ.surjective c
  rw [hψ.2, hφ]

/-- **The identifications of a partial gluing.**  A point is identified with its image under the
isometry of a matched pair of faces. -/
theorem glued_iff {n : ℕ} (G : PartialGluing n) (x y : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) :
    G.Glued x y ↔ ∃ (f g : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)) (φ : Face f.2 → Face g.2),
      G.pairing f = some (g, σ) ∧ IsIsometry φ ∧ (∀ z c, (φ z).1.1 (σ c) = z.1.1 c) ∧
        f.1 = x.1 ∧ g.1 = y.1 ∧ ∃ hx : x.2.1 f.2 = 0, (φ ⟨x.2, hx⟩).1 = y.2 := by
  constructor
  · rintro ⟨a, g, σ, hp, hx, hg, hy⟩
    obtain ⟨φ, ⟨hφ, hσ⟩, -⟩ := existsUnique_isIsometry (G.pairing_opposite _ _ _ hp)
    refine ⟨(x.1, a), g, σ, φ, hp, hφ, hσ, rfl, hg, hx, Subtype.ext (funext fun c => ?_)⟩
    obtain ⟨d, rfl⟩ := σ.surjective c
    exact (hσ _ d).trans (hy d).symm
  · rintro ⟨⟨t, a⟩, g, σ, φ, hp, -, hσ, rfl, hg, hx, hy⟩
    exact ⟨a, g, σ, hp, hx, hg, fun c => by rw [← hy]; exact hσ _ c⟩

end Checks.FaceIsometry
