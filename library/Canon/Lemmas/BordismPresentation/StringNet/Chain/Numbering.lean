import Canon.Lemmas.BordismPresentation.StringNet.Chain.Subdivide
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides

/-!
# The sides of a face in their order, and strictly convex polygons

The darts of a face are numbered by its walk, and so are the parts of its sides. Numbered corners,
at least three, lie on a parabola as the corners of a strictly convex polygon.
-/

namespace BordismPresentation.StringNets

open Set

universe t

variable {D V E F : Type t} [Finite D]

/-- The next dart along the face. -/
def nextDart (M : CombinatorialMapB D V E F) (d : D) : D :=
  (M.rot⁻¹ * M.flip) d

theorem face_nextDart (M : CombinatorialMapB D V E F) (d : D) :
    M.face (nextDart M d) = M.face d := by
  rw [eq_comm, M.face_eq_iff]
  exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

theorem vert_nextDart (M : CombinatorialMapB D V E F) (d : D) :
    M.vert (nextDart M d) = M.vert (M.flip d) := by
  rw [M.vert_eq_iff, nextDart, Equiv.Perm.mul_apply]
  exact ⟨1, by simp⟩

/-- The parts of the sides of the face `f`. -/
def faceParts (M : CombinatorialMapB D V E F) (q : ℕ) (f : F) : Set (D × Fin q) :=
  {d | M.face d = f} ×ˢ univ

theorem mem_faceParts {M : CombinatorialMapB D V E F} {q : ℕ} {f : F} {a : D × Fin q} :
    a ∈ faceParts M q f ↔ M.face a.1 = f := by
  simp [faceParts]

theorem mapsTo_nextPart (M : CombinatorialMapB D V E F) (q : ℕ) (f : F) :
    MapsTo (nextPart (nextDart M)) (faceParts M q f) (faceParts M q f) := fun a ha => by
  rw [mem_faceParts] at ha ⊢
  unfold nextPart
  split_ifs <;> simp [face_nextDart, ha]

theorem injective_nextPart (M : CombinatorialMapB D V E F) (q : ℕ) :
    Function.Injective (nextPart (q := q) (nextDart M)) := by
  rintro ⟨d, r⟩ ⟨d', r'⟩ e
  simp only [nextPart] at e
  have := r.2; have := r'.2
  split_ifs at e with h1 h2 h3 <;> simp only [Prod.mk.injEq, Fin.ext_iff] at e
  · exact Prod.ext e.1 (Fin.ext (show r.1 = r'.1 by omega))
  · omega
  · omega
  · exact Prod.ext ((M.rot⁻¹ * M.flip).injective e.1) (Fin.ext (show r.1 = r'.1 by omega))

open Classical in
/-- The walk from a first side numbers the darts of the face. -/
theorem isNumbering_walk (M : CombinatorialMapB D V E F)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    IsNumbering {d | M.face d = f} (nextDart M)
      (fun d => (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d)
      (_root_.StringNet.walk M (base.1 f)).length := by
  classical
  have hside : ∀ j : Fin (_root_.StringNet.walk M (base.1 f)).length,
      (_root_.StringNet.walk M (base.1 (M.face ((_root_.StringNet.walk M (base.1 f)).get j)))).idxOf
        ((_root_.StringNet.walk M (base.1 f)).get j) = j.1 := fun j => by
    rw [face_side (base := base) f j]
    exact (_root_.StringNet.nodup_walk M _).idxOf_getElem j.1 j.2
  refine ⟨⟨fun d hd => ?_, fun d hd d' hd' e => ?_, fun j hj => ?_⟩,
    fun d hd => (face_nextDart M d).trans hd, fun d hd => ?_⟩
  · obtain rfl : M.face d = f := hd
    exact List.idxOf_lt_length_of_mem ((_root_.StringNet.mem_walk_base_iff M base.2 _ d).2 rfl)
  · obtain rfl : M.face d = f := hd
    simp only [show M.face d' = M.face d from hd'] at e
    exact (List.idxOf_inj ((_root_.StringNet.mem_walk_base_iff M base.2 _ d).2 rfl)).1 e
  · exact ⟨_, face_side (base := base) f ⟨j, hj⟩, hside ⟨j, hj⟩⟩
  · obtain rfl : M.face d = f := hd
    obtain ⟨j, hj⟩ := exists_side (base := base) d
    have hlen : (_root_.StringNet.walk M (base.1 (M.face d))).length =
        Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base.1 (M.face d)) :=
      List.length_iterate _ _ _
    have hmod : (j.1 + 1) % (_root_.StringNet.walk M (base.1 (M.face d))).length <
        (_root_.StringNet.walk M (base.1 (M.face d))).length :=
      Nat.mod_lt _ (length_walk_pos (base := base) _)
    have hkd : (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d = j.1 := by
      have := hside j
      rwa [hj] at this
    have e1 : (_root_.StringNet.walk M (base.1 (M.face d))).get ⟨_, hmod⟩ = nextDart M d := by
      have hd' : (M.rot⁻¹ * M.flip)^[j.1] (base.1 (M.face d)) = d := by
        refine Eq.trans ?_ hj
        exact (List.getElem_iterate _ _ _ _ _).symm
      refine (List.getElem_iterate _ _ _ _ _).trans ?_
      show (M.rot⁻¹ * M.flip)^[(j.1 + 1) %
        (_root_.StringNet.walk M (base.1 (M.face d))).length] _ = _
      simp only [hlen]
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply', hd']
      rfl
    show (_root_.StringNet.walk M (base.1 (M.face (nextDart M d)))).idxOf (nextDart M d) = _
    have h2 := hside ⟨_, hmod⟩
    rw [e1] at h2
    rw [h2]
    simp only [hkd]

section Parabola

variable {ι : Type*} {s : Set ι} {next : ι → ι}

/-- The chord from the corner `a` to the corner `b` has corners strictly on both sides. -/
def IsDiagonal (s : Set ι) (pos : ι → ℂ) (a b : ι) : Prop :=
  (∃ l ∈ s, 0 < cross (pos b - pos a) (pos l - pos a)) ∧
    ∃ l ∈ s, cross (pos b - pos a) (pos l - pos a) < 0

theorem IsDiagonal.symm {pos : ι → ℂ} {a b : ι} (h : IsDiagonal s pos a b) :
    IsDiagonal s pos b a := by
  have e : ∀ z, cross (pos a - pos b) (z - pos b) = -cross (pos b - pos a) (z - pos a) :=
    fun z => by simp only [cross, Complex.sub_re, Complex.sub_im]; ring
  obtain ⟨⟨l, hl, hlp⟩, m, hm, hmn⟩ := h
  exact ⟨⟨m, hm, by rw [e]; linarith⟩, l, hl, by rw [e]; linarith⟩

/-- The point of the parabola over the number of a corner. -/
noncomputable def parabola (k : ι → ℕ) (i : ι) : ℂ :=
  ⟨k i, (k i : ℝ) ^ 2⟩

theorem cross_parabola (k : ι → ℕ) (a b l : ι) :
    cross (parabola k b - parabola k a) (parabola k l - parabola k a) =
      ((k b : ℝ) - k a) * ((k l : ℝ) - k a) * ((k l : ℝ) - k b) := by
  simp only [cross, parabola, Complex.sub_re, Complex.sub_im]; ring

namespace IsNumbering

variable {k : ι → ℕ} {N : ℕ} (h : IsNumbering s next k N)
include h

theorem injOn_next : InjOn next s := fun i hi j hj e => by
  have hi' : k i < N := h.bijOn.mapsTo hi
  have hj' : k j < N := h.bijOn.mapsTo hj
  have e' := congrArg k e
  rw [h.step i hi, h.step j hj] at e'
  refine h.bijOn.injOn hi hj ?_
  rcases Nat.lt_or_ge (k i + 1) N with a | a <;> rcases Nat.lt_or_ge (k j + 1) N with b | b
  · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at e'; omega
  · rw [Nat.mod_eq_of_lt a, show k j + 1 = N by omega, Nat.mod_self] at e'; omega
  · rw [Nat.mod_eq_of_lt b, show k i + 1 = N by omega, Nat.mod_self] at e'; omega
  · omega

/-- Numbered corners on the parabola make a polygon. -/
theorem isPolygon_parabola (hs : s.Finite) (hN : 3 ≤ N) : IsPolygon s next (parabola k) := by
  have hlt : ∀ i ∈ s, k i < N := fun i hi => h.bijOn.mapsTo hi
  have key : ∀ i ∈ s, ∀ z, sideHeight next (parabola k) i (parabola k z) =
      (if k i + 1 < N then ((k z : ℝ) - k i) * ((k z : ℝ) - k i - 1)
        else ((N : ℝ) - 1) * (k z : ℝ) * ((N : ℝ) - 1 - k z)) := by
    intro i hi z
    rw [sideHeight, cross_parabola, h.step i hi]
    split_ifs with h1
    · rw [Nat.mod_eq_of_lt h1]; push_cast; ring
    · have h2 : k i + 1 = N := by have := hlt i hi; omega
      rw [h2, Nat.mod_self]
      have h3 : (k i : ℝ) = N - 1 := by rw [← h2]; push_cast; ring
      rw [h3]; push_cast; ring
  obtain ⟨i₀, hi₀, hk₀⟩ := h.bijOn.surjOn (show 0 ∈ Iio N from mem_Iio.2 (by omega))
  obtain ⟨i₁, hi₁, hk₁⟩ := h.bijOn.surjOn (show 1 ∈ Iio N from mem_Iio.2 (by omega))
  obtain ⟨i₂, hi₂, hk₂⟩ := h.bijOn.surjOn (show 2 ∈ Iio N from mem_Iio.2 (by omega))
  refine ⟨hs, ⟨i₀, hi₀⟩, h.mapsTo, h.injOn_next, fun i hi j hj e => h.bijOn.injOn hi hj ?_,
    fun i hi j hj => ?_, fun i hi => ?_⟩
  · have e1 : (k i : ℝ) = k j := (Complex.ext_iff.1 e).1
    exact_mod_cast e1
  · rw [key i hi]
    have hj' : (k j : ℝ) + 1 ≤ N := by exact_mod_cast hlt j hj
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    split_ifs
    · rcases Nat.lt_trichotomy (k j) (k i) with h1 | h1 | h1
      · have : (k j : ℝ) + 1 ≤ k i := by exact_mod_cast h1
        nlinarith
      · simp [h1]
      · have : (k i : ℝ) + 1 ≤ k j := by exact_mod_cast h1
        nlinarith
    · have : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (N : ℝ) - 1 - k j := by linarith
      have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
      positivity
  · by_cases h1 : k i + 1 < N
    · by_cases h2 : k i = 0
      · exact ⟨i₂, hi₂, by rw [key i hi, if_pos h1, hk₂, h2]; norm_num⟩
      · refine ⟨i₀, hi₀, ?_⟩
        rw [key i hi, if_pos h1, hk₀]
        have : (1 : ℝ) ≤ k i := by exact_mod_cast Nat.pos_of_ne_zero h2
        push_cast; nlinarith
    · refine ⟨i₁, hi₁, ?_⟩
      rw [key i hi, if_neg h1, hk₁]
      have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast; nlinarith

/-- Corners that are no neighbours span diagonals. -/
theorem isDiagonal_parabola {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : k a ≠ k b)
    (h1 : k b ≠ (k a + 1) % N) (h2 : k a ≠ (k b + 1) % N) :
    IsDiagonal s (parabola k) a b := by
  wlog hlt : k a < k b generalizing a b
  · exact (this hb ha hab.symm h2 h1 (by omega)).symm
  have hb' : k b < N := h.bijOn.mapsTo hb
  rw [Nat.mod_eq_of_lt (show k a + 1 < N by omega)] at h1
  have h3 : 0 < k a ∨ k b + 1 < N := by
    by_contra hne
    rw [show k b + 1 = N by omega, Nat.mod_self] at h2
    omega
  obtain ⟨m, hm, hkm⟩ := h.bijOn.surjOn (show k a + 1 ∈ Iio N from mem_Iio.2 (by omega))
  have hab' : (k a : ℝ) + 2 ≤ k b := by exact_mod_cast (show k a + 2 ≤ k b by omega)
  refine ⟨?_, m, hm, ?_⟩
  · rcases h3 with h3 | h3
    · obtain ⟨l, hl, hkl⟩ := h.bijOn.surjOn (show 0 ∈ Iio N from mem_Iio.2 (by omega))
      refine ⟨l, hl, ?_⟩
      have : (1 : ℝ) ≤ k a := by exact_mod_cast h3
      rw [cross_parabola, hkl]
      push_cast
      have : 0 < ((k b : ℝ) - k a) * (k a : ℝ) * k b := by
        have : (0 : ℝ) < k b := by linarith
        have : (0 : ℝ) < (k b : ℝ) - k a := by linarith
        positivity
      linarith
    · obtain ⟨l, hl, hkl⟩ := h.bijOn.surjOn (show k b + 1 ∈ Iio N from mem_Iio.2 (by omega))
      refine ⟨l, hl, ?_⟩
      rw [cross_parabola, hkl]
      push_cast
      have : 0 < ((k b : ℝ) - k a) * ((k b : ℝ) + 1 - k a) := by
        apply mul_pos <;> linarith
      linarith
  · rw [cross_parabola, hkm]
    push_cast
    nlinarith

end IsNumbering

end Parabola

end BordismPresentation.StringNets
