import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.BlockDet
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# The determinant of a quasi-isomorphism of two-term free complexes

A complex `R^n₀ → R^n₁` is recorded by its matrix. A map `f` of such complexes is a
quasi-isomorphism exactly when its cone is split exact, that is when `(f₀, d)` together with a
section `(u, v)` of the last map of the cone is an isomorphism `R^n₀ × R^m₁ ≅ R^m₀ × R^n₁`. The
determinant of this isomorphism, with the sign `(-1) ^ (n₁ * (m₁ + 1))`, is the action of `f` on
`det R^n₀ ⊗ (det R^n₁)⁻¹`. It does not depend on the section, only on the homotopy class of `f`,
and commutes with maps of rings.

## Main statements

* `DetCohomology.TwoTerm.Hom.det_eq`: the determinant computed from any splitting.
* `DetCohomology.TwoTerm.Hom.det_eq_of_homotopy`: homotopy invariance.
* `DetCohomology.TwoTerm.Hom.det_map`: base change.
-/

open Matrix

namespace DetCohomology

universe u

/-- A complex `R^rk₀ → R^rk₁` in degrees `0` and `1`, given by the matrix of its differential. -/
structure TwoTerm (R : Type u) where
  /-- The rank in degree `0`. -/
  rk₀ : ℕ
  /-- The rank in degree `1`. -/
  rk₁ : ℕ
  /-- The matrix of the differential. -/
  d : Matrix (Fin rk₁) (Fin rk₀) R

namespace TwoTerm

variable {R : Type u} [CommRing R] {C D E : TwoTerm R}

/-- A map of two-term complexes. -/
@[ext]
structure Hom (C D : TwoTerm R) where
  /-- The component in degree `0`. -/
  f₀ : Matrix (Fin D.rk₀) (Fin C.rk₀) R
  /-- The component in degree `1`. -/
  f₁ : Matrix (Fin D.rk₁) (Fin C.rk₁) R
  comm : D.d * f₀ = f₁ * C.d

namespace Hom

/-- The identity map. -/
protected def id (C : TwoTerm R) : Hom C C := ⟨1, 1, by rw [Matrix.mul_one, Matrix.one_mul]⟩

/-- The composite, `f` first. -/
protected def comp (f : Hom C D) (g : Hom D E) : Hom C E :=
  ⟨g.f₀ * f.f₀, g.f₁ * f.f₁, by
    rw [← Matrix.mul_assoc, g.comm, Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc]⟩

/-- The map `C₀ ⊕ D₁ → D₀ ⊕ C₁` assembled from `(f₀, d)` and a candidate section `(u, v)`. -/
def block (f : Hom C D) (u : Matrix (Fin D.rk₀) (Fin D.rk₁) R)
    (v : Matrix (Fin C.rk₁) (Fin D.rk₁) R) :
    Matrix (Fin D.rk₀ ⊕ Fin C.rk₁) (Fin C.rk₀ ⊕ Fin D.rk₁) R :=
  fromBlocks f.f₀ u C.d v

/-- The last map of the cone, `D₀ ⊕ C₁ → D₁`, `(x, y) ↦ f₁ y - d x`. -/
def coneMap (f : Hom C D) : Matrix (Fin D.rk₁) (Fin D.rk₀ ⊕ Fin C.rk₁) R :=
  fromCols (-D.d) f.f₁

/-- The cone map sends the two columns of the block matrix to `0` and to `f₁ v - d u`. -/
theorem coneMap_mul_block (f : Hom C D) (u : Matrix (Fin D.rk₀) (Fin D.rk₁) R)
    (v : Matrix (Fin C.rk₁) (Fin D.rk₁) R) :
    f.coneMap * f.block u v = fromCols 0 (f.f₁ * v - D.d * u) := by
  rw [coneMap, block, fromCols_mul_fromBlocks, Matrix.neg_mul, f.comm, neg_add_cancel,
    Matrix.neg_mul, sub_eq_neg_add]

/-- A splitting of the cone of `f`: a section `(u, v)` of its last map that together with
`(f₀, d)` gives an isomorphism. -/
structure Splitting (f : Hom C D) where
  /-- The component of the section in `D₀`. -/
  u : Matrix (Fin D.rk₀) (Fin D.rk₁) R
  /-- The component of the section in `C₁`. -/
  v : Matrix (Fin C.rk₁) (Fin D.rk₁) R
  /-- The inverse of the block matrix. -/
  inv : Matrix (Fin C.rk₀ ⊕ Fin D.rk₁) (Fin D.rk₀ ⊕ Fin C.rk₁) R
  section_eq : f.f₁ * v - D.d * u = 1
  block_mul_inv : f.block u v * inv = 1
  inv_mul_block : inv * f.block u v = 1

/-- A quasi-isomorphism of two-term free complexes: its cone is split exact. -/
def IsQuis (f : Hom C D) : Prop := Nonempty (Splitting f)

/-- Over a nontrivial ring a quasi-isomorphism preserves the Euler characteristic. -/
theorem Splitting.rank_eq [Nontrivial R] {f : Hom C D} (s : Splitting f) :
    D.rk₀ + C.rk₁ = C.rk₀ + D.rk₁ := by
  simpa using Matrix.square_of_invertible _ _ s.block_mul_inv s.inv_mul_block

/-- The sign that makes the determinant multiplicative. -/
def sign (R : Type u) [CommRing R] (n₁ m₁ : ℕ) : R := (-1) ^ (n₁ * (m₁ + 1))

/-- The signed determinant of a block matrix from `C₀ ⊕ D₁` to `D₀ ⊕ C₁`; `1` when the ranks
differ, which happens for an invertible one only over the zero ring. -/
def blockDet (C D : TwoTerm R)
    (M : Matrix (Fin D.rk₀ ⊕ Fin C.rk₁) (Fin C.rk₀ ⊕ Fin D.rk₁) R) : R :=
  if h : D.rk₀ + C.rk₁ = C.rk₀ + D.rk₁ then
    sign R C.rk₁ D.rk₁ * numberedDet (numbering₂ h) (numbering₂ rfl) M
  else 1

open Classical in
/-- The action of a quasi-isomorphism on determinants; `0` for other maps. -/
noncomputable def det (f : Hom C D) : R :=
  if h : f.IsQuis then blockDet C D (f.block h.some.u h.some.v) else 0

/-- Multiplying the block matrix on the right by a matrix of determinant one does not change the
signed determinant. -/
theorem blockDet_mul_right (M : Matrix (Fin D.rk₀ ⊕ Fin C.rk₁) (Fin C.rk₀ ⊕ Fin D.rk₁) R)
    (U : Matrix (Fin C.rk₀ ⊕ Fin D.rk₁) (Fin C.rk₀ ⊕ Fin D.rk₁) R) (hU : U.det = 1) :
    blockDet C D (M * U) = blockDet C D M := by
  unfold blockDet
  split
  · rw [numberedDet_mul _ (numbering₂ rfl), numberedDet_self, hU, mul_one]
  · rfl

/-- Multiplying the block matrix on the left by a matrix of determinant one does not change the
signed determinant. -/
theorem blockDet_mul_left (M : Matrix (Fin D.rk₀ ⊕ Fin C.rk₁) (Fin C.rk₀ ⊕ Fin D.rk₁) R)
    (U : Matrix (Fin D.rk₀ ⊕ Fin C.rk₁) (Fin D.rk₀ ⊕ Fin C.rk₁) R) (hU : U.det = 1) :
    blockDet C D (U * M) = blockDet C D M := by
  unfold blockDet
  split
  · next h => rw [numberedDet_mul _ (numbering₂ h), numberedDet_self, hU, one_mul]
  · rfl

/-- The determinant may be computed from any splitting. -/
theorem det_eq {f : Hom C D} (s : Splitting f) : f.det = blockDet C D (f.block s.u s.v) := by
  have h : f.IsQuis := ⟨s⟩
  rw [det, dif_pos h]
  generalize h.some = t
  let δ : Matrix (Fin D.rk₀ ⊕ Fin C.rk₁) (Fin D.rk₁) R := fromRows (t.u - s.u) (t.v - s.v)
  have hδ : f.coneMap * δ = 0 := by
    rw [coneMap, fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← sub_eq_neg_add, show ∀ a b c e : Matrix (Fin D.rk₁) (Fin D.rk₁) R,
        a - b - (c - e) = (a - c) - (b - e) from fun a b c e => by abel,
      t.section_eq, s.section_eq, sub_self]
  obtain ⟨k, j, hkj⟩ : ∃ k j, s.inv * δ = fromRows k j := ⟨_, _, (fromRows_toRows _).symm⟩
  have hδ' : δ = f.block s.u s.v * fromRows k j := by
    rw [← hkj, ← Matrix.mul_assoc, s.block_mul_inv, Matrix.one_mul]
  have hj : j = 0 := by
    rw [hδ', ← Matrix.mul_assoc, coneMap_mul_block, s.section_eq, fromCols_mul_fromRows,
      Matrix.zero_mul, zero_add, Matrix.one_mul] at hδ
    exact hδ
  subst hj
  rw [block, fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero] at hδ'
  obtain ⟨hu, hv⟩ := fromRows_inj hδ'
  have ht : f.block t.u t.v = f.block s.u s.v * fromBlocks 1 k 0 1 := by
    rw [block, block, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, ← hu, ← hv, sub_add_cancel]
  rw [ht, blockDet_mul_right]
  simp

/-- The determinant of a quasi-isomorphism is a unit. -/
theorem isUnit_det {f : Hom C D} (h : f.IsQuis) : IsUnit f.det := by
  obtain ⟨s⟩ := h
  rw [det_eq s, blockDet]
  split
  · next hN =>
    refine ((isUnit_one.neg).pow _).mul
      (IsUnit.of_mul_eq_one (numberedDet (numbering₂ rfl) (numbering₂ hN) s.inv) ?_)
    rw [← numberedDet_mul, s.block_mul_inv, numberedDet_self, det_one]
  · exact isUnit_one

/-- The identity splits through `(0, 1)`. -/
def splittingId (C : TwoTerm R) : Splitting (Hom.id C) where
  u := 0
  v := 1
  inv := fromBlocks 1 0 (-C.d) 1
  section_eq := by simp [Hom.id]
  block_mul_inv := by simp [Hom.id, block, fromBlocks_multiply]
  inv_mul_block := by simp [Hom.id, block, fromBlocks_multiply]

/-- The determinant of the identity is `1`. -/
theorem det_id (C : TwoTerm R) : (Hom.id C).det = 1 := by
  rw [det_eq (splittingId C), blockDet, dif_pos rfl, numberedDet_self]
  simp [block, splittingId, Hom.id, sign, (Nat.even_mul_succ_self C.rk₁).neg_one_pow]

/-- Two maps are homotopic through `h : C₁ → D₀`. -/
def IsHomotopy (f g : Hom C D) (h : Matrix (Fin D.rk₀) (Fin C.rk₁) R) : Prop :=
  g.f₀ = f.f₀ + h * C.d ∧ g.f₁ = f.f₁ + D.d * h

/-- A homotopy carries a splitting to a splitting. -/
def Splitting.ofHomotopy {f g : Hom C D} (s : Splitting f)
    {h : Matrix (Fin D.rk₀) (Fin C.rk₁) R} (hfg : IsHomotopy f g h) : Splitting g where
  u := s.u + h * s.v
  v := s.v
  inv := s.inv * fromBlocks 1 (-h) 0 1
  section_eq := by
    rw [hfg.2, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, add_sub_add_right_eq_sub]
    exact s.section_eq
  block_mul_inv := by
    have e : g.block (s.u + h * s.v) s.v = fromBlocks 1 h 0 1 * f.block s.u s.v := by
      simp [block, fromBlocks_multiply, hfg.1]
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ s.inv, s.block_mul_inv, Matrix.one_mul,
      fromBlocks_multiply]
    simp
  inv_mul_block := by
    have e : g.block (s.u + h * s.v) s.v = fromBlocks 1 h 0 1 * f.block s.u s.v := by
      simp [block, fromBlocks_multiply, hfg.1]
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks 1 (-h) 0 1), fromBlocks_multiply]
    simpa using s.inv_mul_block

/-- Homotopic quasi-isomorphisms have the same determinant. -/
theorem det_eq_of_homotopy {f g : Hom C D} (hf : f.IsQuis)
    {h : Matrix (Fin D.rk₀) (Fin C.rk₁) R} (hfg : IsHomotopy f g h) : g.det = f.det := by
  obtain ⟨s⟩ := hf
  rw [det_eq s, det_eq (s.ofHomotopy hfg)]
  have e : g.block (s.u + h * s.v) s.v = fromBlocks 1 h 0 1 * f.block s.u s.v := by
    simp [block, fromBlocks_multiply, hfg.1]
  rw [Splitting.ofHomotopy, e, blockDet_mul_left]
  simp

end Hom

variable {S : Type u} [CommRing S]

/-- The base change of a complex along a ring map. -/
abbrev map (C : TwoTerm R) (φ : R →+* S) : TwoTerm S := ⟨C.rk₀, C.rk₁, C.d.map φ⟩

namespace Hom

/-- The base change of a map along a ring map. -/
def map (f : Hom C D) (φ : R →+* S) : Hom (C.map φ) (D.map φ) :=
  ⟨f.f₀.map φ, f.f₁.map φ,
    (Matrix.map_mul).symm.trans ((congrArg (·.map φ) f.comm).trans Matrix.map_mul)⟩

/-- The base change of a splitting. -/
def Splitting.map {f : Hom C D} (s : Splitting f) (φ : R →+* S) : Splitting (f.map φ) where
  u := s.u.map φ
  v := s.v.map φ
  inv := s.inv.map φ
  section_eq := by
    have h := congrArg (·.map φ) s.section_eq
    rw [Matrix.map_sub φ (fun a b => map_sub φ a b), Matrix.map_mul, Matrix.map_mul] at h
    exact h.trans (Matrix.map_one φ (map_zero φ) (map_one φ))
  block_mul_inv := by
    have h := congrArg (·.map φ) s.block_mul_inv
    rw [Matrix.map_mul, block, fromBlocks_map] at h
    exact h.trans (Matrix.map_one φ (map_zero φ) (map_one φ))
  inv_mul_block := by
    have h := congrArg (·.map φ) s.inv_mul_block
    rw [Matrix.map_mul, block, fromBlocks_map] at h
    exact h.trans (Matrix.map_one φ (map_zero φ) (map_one φ))

/-- Determinants commute with base change. -/
theorem det_map {f : Hom C D} (hf : f.IsQuis) (φ : R →+* S) : (f.map φ).det = φ f.det := by
  obtain ⟨s⟩ := hf
  rw [det_eq s, det_eq (s.map φ)]
  show blockDet (C.map φ) (D.map φ)
    (fromBlocks (f.f₀.map φ) (s.u.map φ) (C.d.map φ) (s.v.map φ)) = _
  rw [← fromBlocks_map]
  unfold blockDet
  split
  · simp [sign, numberedDet_map, block]
  · rw [map_one]

end Hom

end TwoTerm

end DetCohomology
