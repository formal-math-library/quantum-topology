/-
Ideal triangulations with fitting horospheres as gluings of ideal tetrahedra.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.IdealVectors
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Placed tetrahedra with fitting horospheres

A shape with positive imaginary part and a scale at each vertex give an ideal tetrahedron with
horospheres.  When the horospheres cut the same lengths from the edges on both sides of every
face, each face is paired by one isometry that carries horospheres to horospheres, and the
opposite vertices lie on opposite sides.  Moving the tetrahedra along a spanning tree makes its
pairings trivial.

## Main results

* `SpineCalculus.IsFitted`, `SpineCalculus.exists_isFitted`: scales from lengths of edges.
* `SpineCalculus.idealGluing`, `SpineCalculus.isMatched_idealGluing`.
* `SpineCalculus.exists_connected_frames`: frames along a spanning tree.
-/

noncomputable section

open Matrix Canon Canon.IdealTetrahedron TuraevViro
open scoped MatrixGroups

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The vectors at the vertices of the tetrahedra of shapes `z`, placed by frames `g` and scaled
by `c`. -/
def placedVector (z : T.Tet → ℂ) (g : T.Tet → SL(2, ℂ)) (c : T.Tet → Fin 4 → ℂ) (t : T.Tet)
    (a : Fin 4) : Fin 2 → ℂ :=
  c t a • ((g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ standardVector (z t) a)

/-- The horospheres of the scales `c` fit: on both sides of every face the three edges have the
same lengths between them. -/
structure IsFitted (z : T.Tet → ℂ) (c : T.Tet → Fin 4 → ℂ) : Prop where
  oriented : T.IsOrientedIdeal
  im_pos : ∀ t, 0 < (z t).im
  scale_ne_zero : ∀ t a, c t a ≠ 0
  norm_eq : ∀ t a b b', b ≠ a → b' ≠ a →
    ‖c t b * c t b' * vecDet (standardVector (z t) b) (standardVector (z t) b')‖ =
      ‖c (T.neighbourSide t a).1 (T.gluingPerm t a b) *
          c (T.neighbourSide t a).1 (T.gluingPerm t a b') *
        vecDet (standardVector (z (T.neighbourSide t a).1) (T.gluingPerm t a b))
          (standardVector (z (T.neighbourSide t a).1) (T.gluingPerm t a b'))‖

/-- The condition on a pairing of a face: it carries the horospheres of one side to the other. -/
def IsFacePairing (v : T.Tet → Fin 4 → Fin 2 → ℂ) (t : T.Tet) (a : Fin 4) (P : SL(2, ℂ)) : Prop :=
  ∀ b, b ≠ a → nullForm ((P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v t b) =
    nullForm (v (T.neighbourSide t a).1 (T.gluingPerm t a b))

/-- The gluing of ideal tetrahedra with horospheres of placed shapes. -/
def idealGluing (z : T.Tet → ℂ) (g : T.Tet → SL(2, ℂ)) (c : T.Tet → Fin 4 → ℂ) :
    IdealGluing T.Tet where
  vertex := placedVector T z g c
  neighbour t a := (T.neighbourSide t a).1
  perm := T.gluingPerm
  pairing t a := Classical.epsilon (IsFacePairing T (placedVector T z g c) t a)

variable {T} {z : T.Tet → ℂ} {g : T.Tet → SL(2, ℂ)} {c : T.Tet → Fin 4 → ℂ}

/-- The determinants of placed vectors. -/
theorem vecDet_placedVector (g : T.Tet → SL(2, ℂ)) (t : T.Tet) (a b : Fin 4) :
    vecDet (placedVector T z g c t a) (placedVector T z g c t b) =
      c t a * c t b * vecDet (standardVector (z t) a) (standardVector (z t) b) := by
  simp only [placedVector, vecDet_smul_left, vecDet_smul_right, IdealGluing.vecDet_mulVec]
  ring

namespace IsFitted

variable (h : IsFitted T z c)
include h

/-- No shape is degenerate. -/
theorem shape_ne (t : T.Tet) : z t ≠ 0 ∧ z t ≠ 1 :=
  ⟨fun e => (h.im_pos t).ne' (by simp [e]), fun e => (h.im_pos t).ne' (by simp [e])⟩

/-- The three parameters have positive imaginary part. -/
theorem edgeParameters_im_pos (t : T.Tet) (j : Fin 3) :
    0 < (UpperHalfSpace.edgeParameters (z t) j).im := by
  have h0 := Complex.normSq_pos.2 (h.shape_ne t).1
  have h1 := Complex.normSq_pos.2 (sub_ne_zero.2 (h.shape_ne t).2.symm)
  fin_cases j
  · exact h.im_pos t
  · simp [UpperHalfSpace.edgeParameters, Complex.inv_im]
    exact div_pos (h.im_pos t) h1
  · simp [UpperHalfSpace.edgeParameters, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (h.im_pos t)) h0

/-- Different vertices are different lines. -/
theorem vecDet_placedVector_ne_zero (g : T.Tet → SL(2, ℂ)) (t : T.Tet) {a b : Fin 4}
    (hab : a ≠ b) : vecDet (placedVector T z g c t a) (placedVector T z g c t b) ≠ 0 := by
  rw [vecDet_placedVector]
  exact mul_ne_zero (mul_ne_zero (h.scale_ne_zero t a) (h.scale_ne_zero t b))
    (vecDet_standardVector_ne_zero (h.shape_ne t).1 (h.shape_ne t).2 hab)

/-- In an even order of the vertices the cross ratio is the parameter of the first edge. -/
theorem crossRatio_placedVector (g : T.Tet → SL(2, ℂ)) (t : T.Tet) {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = 1) :
    crossRatio (placedVector T z g c t (π 0)) (placedVector T z g c t (π 1))
        (placedVector T z g c t (π 2)) (placedVector T z g c t (π 3)) =
      UpperHalfSpace.edgeParameters (z t) (leadingEdge π).parameterIndex := by
  simp only [placedVector]
  rw [crossRatio_smul (h.scale_ne_zero t _) (h.scale_ne_zero t _) (h.scale_ne_zero t _)
    (h.scale_ne_zero t _), crossRatio_mulVec,
    crossRatio_standardVector (h.shape_ne t).1 (h.shape_ne t).2 hπ]

/-- In an odd order the cross ratio is the inverse parameter. -/
theorem crossRatio_placedVector_odd (g : T.Tet → SL(2, ℂ)) (t : T.Tet) {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = -1) :
    crossRatio (placedVector T z g c t (π 0)) (placedVector T z g c t (π 1))
        (placedVector T z g c t (π 2)) (placedVector T z g c t (π 3)) =
      (UpperHalfSpace.edgeParameters (z t) (leadingEdge π).parameterIndex)⁻¹ := by
  have hs : Equiv.Perm.sign (π * Equiv.swap 2 3) = 1 := by
    rw [Equiv.Perm.sign_mul, hπ, Equiv.Perm.sign_swap (by decide)]
    rfl
  have hl : leadingEdge (π * Equiv.swap 2 3) = leadingEdge π := by
    apply Subtype.ext
    simp [leadingEdge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  rw [← hl, ← h.crossRatio_placedVector g t hs, crossRatio_inv]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]

/-- The three vertices of a side are three lines. -/
theorem vecDet_side_ne_zero (g : T.Tet → SL(2, ℂ)) (t : T.Tet) (a : Fin 4) (i j : Fin 3)
    (hij : i ≠ j) :
    vecDet (placedVector T z g c t (a.succAbove i)) (placedVector T z g c t (a.succAbove j)) ≠ 0 :=
  h.vecDet_placedVector_ne_zero g t (Fin.succAbove_right_injective.ne hij)

/-- Every face has a pairing. -/
theorem exists_isFacePairing (g : T.Tet → SL(2, ℂ)) (t : T.Tet) (a : Fin 4) :
    ∃ P, IsFacePairing T (placedVector T z g c) t a P := by
  obtain ⟨P, hP⟩ := exists_nullForm_mulVec_eq
    (p := fun i => placedVector T z g c t (a.succAbove i))
    (q := fun i =>
      placedVector T z g c (T.neighbourSide t a).1 (T.gluingPerm t a (a.succAbove i)))
    (h.vecDet_side_ne_zero g t a) fun i j => by
      rw [vecDet_placedVector, vecDet_placedVector]
      exact h.norm_eq t a _ _ (Fin.succAbove_ne a i) (Fin.succAbove_ne a j)
  refine ⟨P, fun b hb => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
  exact hP i

/-- The pairing of the gluing pairs the face. -/
theorem isFacePairing_pairing (g : T.Tet → SL(2, ℂ)) (t : T.Tet) (a : Fin 4) :
    IsFacePairing T (placedVector T z g c) t a ((idealGluing T z g c).pairing t a) :=
  Classical.epsilon_spec (h.exists_isFacePairing g t a)

/-- The pairing of a face is unique as an isometry. -/
theorem toIsometryEquiv_pairing_eq {g : T.Tet → SL(2, ℂ)} {t : T.Tet} {a : Fin 4} {P : SL(2, ℂ)}
    (hP : IsFacePairing T (placedVector T z g c) t a P) :
    (idealGluing T z g c).pairingIsometry t a = UpperHalfSpace3.toIsometryEquiv P :=
  toIsometryEquiv_eq_of_nullForm_mulVec_eq (h.vecDet_side_ne_zero g t a) fun i =>
    (h.isFacePairing_pairing g t a _ (Fin.succAbove_ne a i)).trans
      (hP _ (Fin.succAbove_ne a i)).symm

/-- Pairing back undoes the pairing. -/
theorem pairingIsometry_back (g : T.Tet → SL(2, ℂ)) (t : T.Tet) (a : Fin 4) :
    (idealGluing T z g c).pairingIsometry (T.neighbourSide t a).1 (T.gluingPerm t a a) =
      ((idealGluing T z g c).pairingIsometry t a)⁻¹ := by
  rw [show ((idealGluing T z g c).pairingIsometry t a)⁻¹ =
    UpperHalfSpace3.toIsometryEquiv ((idealGluing T z g c).pairing t a)⁻¹ from
      (map_inv _ _).symm]
  refine h.toIsometryEquiv_pairing_eq fun b hb => ?_
  rw [T.gluingPerm_apply_self, T.neighbourSide_neighbourSide, T.gluingPerm_neighbourSide]
  refine IdealGluing.nullForm_inv_mulVec _ ?_
  obtain ⟨b, rfl⟩ := (T.gluingPerm t a).surjective b
  rw [Equiv.symm_apply_apply]
  exact h.isFacePairing_pairing g t a b fun e => hb (by rw [e])

/-- Each pairing carries the horospheres of a face to those of its partner and the opposite
vertex to the other side. -/
theorem isMatched_idealGluing (g : T.Tet → SL(2, ℂ)) : (idealGluing T z g c).IsMatched where
  independent t := by
    refine isIndependent_of_crossRatio (h.vecDet_placedVector_ne_zero g t (by decide))
      (h.vecDet_placedVector_ne_zero g t (by decide))
      (h.vecDet_placedVector_ne_zero g t (by decide))
      (h.vecDet_placedVector_ne_zero g t (by decide)) ?_
    have := h.crossRatio_placedVector g t (π := 1) (by simp)
    simp only [Equiv.Perm.one_apply] at this
    show (crossRatio (placedVector T z g c t 0) (placedVector T z g c t 1)
      (placedVector T z g c t 2) (placedVector T z g c t 3)).im ≠ 0
    rw [this]
    exact (h.edgeParameters_im_pos t _).ne'
  nullForm_pairing t a b hb := h.isFacePairing_pairing g t a b hb
  opposite t a := by
    obtain ⟨τ, hτ, hτ2⟩ : ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧ τ 2 = a := by
      revert a
      decide +kernel
    subst hτ2
    set P := (idealGluing T z g c).pairing t (τ 2) with hP
    set n := (T.neighbourSide t (τ 2)).1 with hn
    set π := T.gluingPerm t (τ 2) with hπ
    have hside : ∀ i, i ≠ 2 → ∃ ε : ℂ, ε ≠ 0 ∧
        (P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ placedVector T z g c t (τ i) =
          ε • placedVector T z g c n (π (τ i)) := fun i hi =>
      IdealGluing.exists_smul_of_nullForm_eq
        (ne_zero_of_vecDet_ne_zero (h.vecDet_placedVector_ne_zero g n
          (a := π (τ i)) (b := π (τ 2)) (π.injective.ne (τ.injective.ne hi)))).1
        (h.isFacePairing_pairing g t (τ 2) (τ i) (τ.injective.ne hi))
    obtain ⟨ε₀, hε₀, e₀⟩ := hside 0 (by decide)
    obtain ⟨ε₁, hε₁, e₁⟩ := hside 1 (by decide)
    obtain ⟨ε₃, hε₃, e₃⟩ := hside 3 (by decide)
    have hind : IsIndependent ((idealGluing T z g c).vertex n) := by
      refine isIndependent_of_crossRatio (h.vecDet_placedVector_ne_zero g n (by decide))
        (h.vecDet_placedVector_ne_zero g n (by decide))
        (h.vecDet_placedVector_ne_zero g n (by decide))
        (h.vecDet_placedVector_ne_zero g n (by decide)) ?_
      have := h.crossRatio_placedVector g n (π := 1) (by simp)
      simp only [Equiv.Perm.one_apply] at this
      show (crossRatio (placedVector T z g c n 0) (placedVector T z g c n 1)
        (placedVector T z g c n 2) (placedVector T z g c n 3)).im ≠ 0
      rw [this]
      exact (h.edgeParameters_im_pos n _).ne'
    refine coord_neg_of_crossRatio (τ := π * τ) hind ?_ ?_
    · have := h.vecDet_placedVector_ne_zero g t (a := τ 1) (b := τ 2) (τ.injective.ne (by decide))
      rw [← IdealGluing.vecDet_mulVec P, e₁, vecDet_smul_left] at this
      exact right_ne_zero_of_mul this
    · have hodd : Equiv.Perm.sign (π * τ) = -1 := by
        rw [Equiv.Perm.sign_mul, h.oriented.sign_gluingPerm, hτ, mul_one]
      have hk : crossRatio (placedVector T z g c n ((π * τ) 0))
          (placedVector T z g c n ((π * τ) 1))
          ((P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ placedVector T z g c t (τ 2))
          (placedVector T z g c n ((π * τ) 3)) =
          UpperHalfSpace.edgeParameters (z t) (leadingEdge τ).parameterIndex := by
        have e := crossRatio_mulVec P (placedVector T z g c t (τ 0)) (placedVector T z g c t (τ 1))
          (placedVector T z g c t (τ 2)) (placedVector T z g c t (τ 3))
        rw [e₀, e₁, e₃,
          ← one_smul ℂ ((P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ placedVector T z g c t (τ 2)),
          crossRatio_smul hε₀ hε₁ one_ne_zero hε₃, h.crossRatio_placedVector g t hτ] at e
        exact e
      show (crossRatio (placedVector T z g c n ((π * τ) 0)) (placedVector T z g c n ((π * τ) 1))
        (placedVector T z g c n ((π * τ) 2)) (placedVector T z g c n ((π * τ) 3))).im *
          (crossRatio (placedVector T z g c n ((π * τ) 0)) (placedVector T z g c n ((π * τ) 1))
            ((P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ placedVector T z g c t (τ 2))
            (placedVector T z g c n ((π * τ) 3))).im < 0
      rw [hk, h.crossRatio_placedVector_odd g n hodd]
      refine mul_neg_of_neg_of_pos ?_ (h.edgeParameters_im_pos t _)
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (h.edgeParameters_im_pos n _))
        (Complex.normSq_pos.2 fun e => (h.edgeParameters_im_pos n _).ne' (by rw [e]; rfl))
  neighbour_neighbour t a := by
    show (T.neighbourSide (T.neighbourSide t a).1 (T.gluingPerm t a a)).1 = t
    rw [T.gluingPerm_apply_self, T.neighbourSide_neighbourSide]
  perm_neighbour t a := by
    show T.gluingPerm (T.neighbourSide t a).1 (T.gluingPerm t a a) = (T.gluingPerm t a).symm
    rw [T.gluingPerm_apply_self, T.gluingPerm_neighbourSide]
  ne_self t a := fun ⟨e, e'⟩ =>
    T.neighbourSide_ne t a (Prod.ext e ((T.gluingPerm_apply_self t a).symm.trans e'))

end IsFitted

/-! ### Scales from lengths -/

/-- Glued edges of tetrahedra are one edge of the triangulation. -/
theorem edge_gluingPerm (T : GluedTetrahedra M) {t : T.Tet} {a b b' : Fin 4} (hbb : b ≠ b')
    (hb : b ≠ a) (hb' : b' ≠ a) :
    T.edge (T.neighbourSide t a).1 ⟨{T.gluingPerm t a b, T.gluingPerm t a b'},
        Finset.card_pair ((T.gluingPerm t a).injective.ne hbb)⟩ =
      T.edge t ⟨{b, b'}, Finset.card_pair hbb⟩ := by
  obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = a := by simp [hf]
  cases β
  · simp only [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact (Quot.sound ⟨f, rfl, by simp [Ne.symm hb, Ne.symm hb'], rfl, by simp⟩).symm
  · simp only [T.neighbourSide_side_true, T.gluingPerm_side_true]
    refine Quot.sound ⟨f, rfl, ?_, rfl, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Equiv.eq_symm_apply, T.perm_apex]
    exact ⟨Ne.symm hb, Ne.symm hb'⟩

open Classical in
/-- Lengths of the edges give fitting scales when in each tetrahedron the products at the three
pairs of opposite edges are proportional to `|1 - z|`, `|z|` and `1`. -/
theorem exists_isFitted (hT : T.IsOrientedIdeal) (hz : ∀ t, 0 < (z t).im) (len : T.Edge → ℝ)
    (hlen : ∀ e, 0 < len e)
    (h01 : ∀ t, len (T.edge t ⟨{0, 1}, rfl⟩) * len (T.edge t ⟨{2, 3}, rfl⟩) =
      ‖1 - z t‖ * (len (T.edge t ⟨{0, 3}, rfl⟩) * len (T.edge t ⟨{1, 2}, rfl⟩)))
    (h02 : ∀ t, len (T.edge t ⟨{0, 2}, rfl⟩) * len (T.edge t ⟨{1, 3}, rfl⟩) =
      ‖z t‖ * (len (T.edge t ⟨{0, 3}, rfl⟩) * len (T.edge t ⟨{1, 2}, rfl⟩))) :
    ∃ c, IsFitted T z c := by
  let L : T.Tet → Fin 4 → Fin 4 → ℝ := fun t a b =>
    if hab : a ≠ b then len (T.edge t ⟨{a, b}, Finset.card_pair hab⟩) else 0
  have hL : ∀ t a b, a ≠ b → 0 < L t a b := fun t a b hab => by simp [L, hab, hlen]
  have hsymm : ∀ t a b, L t a b = L t b a := fun t a b => by
    by_cases hab : a = b
    · simp [L, hab]
    · simp [L, hab, Ne.symm hab, Finset.pair_comm a b]
  let r : T.Tet → ℝ := fun t => √(L t 0 1 * L t 0 2 / L t 1 2)
  have hrsq : ∀ t, r t ^ 2 = L t 0 1 * L t 0 2 / L t 1 2 := fun t =>
    Real.sq_sqrt (div_pos (mul_pos (hL t _ _ (by decide)) (hL t _ _ (by decide)))
      (hL t _ _ (by decide))).le
  have hr : ∀ t, 0 < r t := fun t => Real.sqrt_pos.2
    (div_pos (mul_pos (hL t _ _ (by decide)) (hL t _ _ (by decide))) (hL t _ _ (by decide)))
  let s : T.Tet → Fin 4 → ℝ := fun t => ![r t, L t 0 1 / r t, L t 0 2 / r t, L t 0 3 / r t]
  have hs : ∀ t a, 0 < s t a := fun t a => by
    fin_cases a <;> simp [s, hr t, div_pos (hL t 0 1 (by decide)) (hr t),
      div_pos (hL t 0 2 (by decide)) (hr t), div_pos (hL t 0 3 (by decide)) (hr t)]
  have key : ∀ t a b, a ≠ b →
      s t a * s t b * ‖vecDet (standardVector (z t) a) (standardVector (z t) b)‖ = L t a b := by
    intro t
    have e0 := (hr t).ne'
    have e12 := (hL t 1 2 (by decide)).ne'
    have q := hrsq t
    field_simp at q
    have e01 : L t 0 1 * L t 2 3 = ‖1 - z t‖ * (L t 0 3 * L t 1 2) := h01 t
    have e02 : L t 0 2 * L t 1 3 = ‖z t‖ * (L t 0 3 * L t 1 2) := h02 t
    have sym : ∀ a b, a ≠ b →
        s t a * s t b * ‖vecDet (standardVector (z t) a) (standardVector (z t) b)‖ = L t a b →
        s t b * s t a * ‖vecDet (standardVector (z t) b) (standardVector (z t) a)‖ = L t b a := by
      intro a b _ h
      rw [vecDet_swap, norm_neg, mul_comm (s t b), hsymm, h]
    have k01 : s t 0 * s t 1 * ‖vecDet (standardVector (z t) 0) (standardVector (z t) 1)‖ =
        L t 0 1 := by
      simp [s, standardVector, vecDet]
      field_simp
    have k02 : s t 0 * s t 2 * ‖vecDet (standardVector (z t) 0) (standardVector (z t) 2)‖ =
        L t 0 2 := by
      simp [s, standardVector, vecDet]
      field_simp
    have k03 : s t 0 * s t 3 * ‖vecDet (standardVector (z t) 0) (standardVector (z t) 3)‖ =
        L t 0 3 := by
      simp [s, standardVector, vecDet]
      field_simp
    have k12 : s t 1 * s t 2 * ‖vecDet (standardVector (z t) 1) (standardVector (z t) 2)‖ =
        L t 1 2 := by
      simp [s, standardVector, vecDet]
      field_simp
      linear_combination -q
    have k13 : s t 1 * s t 3 * ‖vecDet (standardVector (z t) 1) (standardVector (z t) 3)‖ =
        L t 1 3 := by
      simp [s, standardVector, vecDet]
      field_simp
      refine mul_right_cancel₀ (hL t 0 2 (by decide)).ne' ?_
      linear_combination (-(r t) ^ 2) * e02 + (-(L t 0 3 * ‖z t‖)) * q
    have k23 : s t 2 * s t 3 * ‖vecDet (standardVector (z t) 2) (standardVector (z t) 3)‖ =
        L t 2 3 := by
      simp [s, standardVector, vecDet]
      field_simp
      refine mul_right_cancel₀ (hL t 0 1 (by decide)).ne' ?_
      linear_combination (-(r t) ^ 2) * e01 + (-(L t 0 3 * ‖1 - z t‖)) * q
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | assumption
      | exact sym _ _ (by decide) (by assumption)
  refine ⟨fun t a => (s t a : ℂ), hT, hz, fun t a => by exact_mod_cast (hs t a).ne', ?_⟩
  intro t a b b' hb hb'
  by_cases hbb : b = b'
  · simp [hbb]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs _ _)]
  rw [key _ _ _ hbb, key _ _ _ ((T.gluingPerm t a).injective.ne hbb)]
  simp only [L, dif_pos hbb, dif_pos (show T.gluingPerm t a b ≠ T.gluingPerm t a b' from
    (T.gluingPerm t a).injective.ne hbb)]
  exact congrArg len (edge_gluingPerm T hbb hb hb').symm

/-! ### Frames along a spanning tree -/

/-- The face `(t, a)` is paired by the identity. -/
def IsTrivialFace (v : T.Tet → Fin 4 → Fin 2 → ℂ) (t t' : T.Tet) : Prop :=
  ∃ a, (T.neighbourSide t a).1 = t' ∧ IsFacePairing T v t a 1

/-- A trivially paired face has the identity as pairing. -/
theorem IsFitted.exists_pairing_eq_one (h : IsFitted T z c) {t t' : T.Tet}
    (ht : IsTrivialFace (placedVector T z g c) t t') :
    ∃ a, (idealGluing T z g c).neighbour t a = t' ∧
      (idealGluing T z g c).pairingIsometry t a = 1 := by
  obtain ⟨a, ha, hP⟩ := ht
  exact ⟨a, ha, (h.toIsometryEquiv_pairing_eq hP).trans (map_one _)⟩

open Classical in
/-- Connected tetrahedra can be moved so that trivially paired faces connect them. -/
theorem exists_connected_frames (h : IsFitted T z c)
    (hconn : ∀ t t', Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') t t') :
    ∃ g : T.Tet → SL(2, ℂ), ∀ t t',
      Relation.EqvGen (IsTrivialFace (placedVector T z g c)) t t' := by
  rcases isEmpty_or_nonempty T.Tet with hE | ⟨⟨t₀⟩⟩
  · exact ⟨fun _ => 1, fun t => (hE.false t).elim⟩
  let R : (T.Tet → SL(2, ℂ)) → Finset T.Tet → T.Tet → T.Tet → Prop := fun g S x y =>
    x ∈ S ∧ y ∈ S ∧ IsTrivialFace (placedVector T z g c) x y
  have grow : ∀ n, ∀ (S : Finset T.Tet) (g : T.Tet → SL(2, ℂ)), t₀ ∈ S → Sᶜ.card = n →
      (∀ t ∈ S, Relation.EqvGen (R g S) t₀ t) →
      ∃ g : T.Tet → SL(2, ℂ), ∀ t, Relation.EqvGen (R g Finset.univ) t₀ t := by
    intro n
    induction n with
    | zero =>
      intro S g _ hc hS
      rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hc
      subst hc
      exact ⟨g, fun t => hS t (Finset.mem_univ t)⟩
    | succ n ih =>
      intro S g h0 hc hS
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < Sᶜ.card by omega)
      obtain ⟨x, a, hx, ha⟩ : ∃ x a, x ∈ S ∧ (T.neighbourSide x a).1 ∉ S := by
        by_contra hne
        push Not at hne
        refine Finset.mem_compl.1 hu ?_
        have : ∀ x y, Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') x y →
            (x ∈ S ↔ y ∈ S) := by
          intro x y hxy
          induction hxy with
          | rel x y hxy =>
            obtain ⟨a, rfl⟩ := hxy
            refine ⟨fun hx => hne x a hx, fun hy => ?_⟩
            have := hne _ (T.neighbourSide x a).2 hy
            rwa [T.neighbourSide_neighbourSide] at this
          | refl => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        exact (this t₀ u (hconn t₀ u)).1 h0
      set y := (T.neighbourSide x a).1 with hy
      set P := (idealGluing T z g c).pairing x a with hP
      set g' := Function.update g y (P⁻¹ * g y) with hg'
      have hv : ∀ t ∈ S, placedVector T z g' c t = placedVector T z g c t := fun t ht => by
        funext b
        rw [placedVector, placedVector, hg',
          Function.update_of_ne (show t ≠ y from fun e => ha (e ▸ ht))]
      have hv' : ∀ b, placedVector T z g' c y b =
          ((P⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ placedVector T z g c y b := fun b => by
        rw [placedVector, placedVector, hg', Function.update_self, mulVec_smul,
          Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
      have hmono : ∀ t ∈ S, Relation.EqvGen (R g' (insert y S)) t₀ t := fun t ht => by
        refine Relation.EqvGen.mono (fun p q hpq => ?_) _ _ (hS t ht)
        obtain ⟨hp, hq, b, hb, hP'⟩ := hpq
        refine ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem hq, b, hb, fun d hd => ?_⟩
        rw [hv p hp, hb, hv q hq, ← hb]
        exact hP' d hd
      refine ih (insert y S) g' (Finset.mem_insert_of_mem h0) ?_ fun t ht => ?_
      · rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 ha), hc]
        rfl
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · refine (hmono x hx).trans _ _ _ (.rel _ _ ⟨Finset.mem_insert_of_mem hx,
            Finset.mem_insert_self _ _, a, rfl, fun b hb => ?_⟩)
          rw [← hy, hv', hv x hx, Matrix.SpecialLinearGroup.coe_one, one_mulVec]
          exact (IdealGluing.nullForm_inv_mulVec _ (h.isFacePairing_pairing g x a b hb)).symm
        · exact hmono t ht
  obtain ⟨g, hg⟩ := grow _ {t₀} (fun _ => 1) (Finset.mem_singleton_self _) rfl fun t ht =>
    Finset.mem_singleton.1 ht ▸ .refl _
  refine ⟨g, fun t t' => ?_⟩
  exact Relation.EqvGen.mono (fun _ _ hpq => hpq.2.2) _ _ ((hg t).symm.trans _ _ _ (hg t'))

end SpineCalculus

end
