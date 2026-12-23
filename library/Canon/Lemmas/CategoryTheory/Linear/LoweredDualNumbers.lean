import Canon.Lemmas.CategoryTheory.Linear.KoszulDG

/-!
# Dual numbers with a generator of degree `-1`

The dual numbers `R[ε]/(ε²)` over a commutative ring `R`, with `ε` in degree `-1` and zero
differential, as a differential graded symmetric monoidal category `LoweredDual R` with one object:
the Koszul category of `0` with the opposite grading.  It has morphisms of negative degree.
-/

universe u

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

/-- The one object of the dual numbers over `R` with a generator of degree `-1`. -/
def LoweredDual (R : Type u) [CommRing R] : Type := KoszulDG (0 : R)

namespace LoweredDual

variable (R : Type u) [CommRing R]

/-- The one object. -/
abbrev star : LoweredDual R := (KoszulDG.star : KoszulDG (0 : R))

/-- The morphisms are the dual numbers, composed by their product. -/
instance : Category.{u} (LoweredDual R) := inferInstanceAs (Category (KoszulDG (0 : R)))

/-- The morphisms are added as pairs. -/
instance : Preadditive (LoweredDual R) := inferInstanceAs (Preadditive (KoszulDG (0 : R)))

/-- Scalars act on morphisms as on pairs. -/
instance : Linear R (LoweredDual R) := inferInstanceAs (Linear R (KoszulDG (0 : R)))

/-- The pairs `(a, b)`, read as `a + bε`, of degree `n`. -/
def deg (n : ℤ) : Submodule R (R × R) := KoszulDG.deg R (-n)

variable {R}

/-- A homogeneous element is a scalar in degree `0`, a multiple of `ε` in degree `-1`, or zero. -/
theorem mem_deg {n : ℤ} {x : R × R} : x ∈ deg R n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ -1 → x.2 = 0) := by
  rw [deg, KoszulDG.mem_deg]
  exact and_congr (by rw [neg_ne_zero]) (by rw [Ne, Ne, neg_eq_iff_eq_neg])

/-- The part of an element in degree `n`, which is its scalar part in degree `0`, its part along
`ε` in degree `-1`, and zero in other degrees. -/
def part (n : ℤ) : R × R →ₗ[R] deg R n :=
  ((if n = 0 then LinearMap.inl R R R ∘ₗ LinearMap.fst R R R else
    if n = -1 then LinearMap.inr R R R ∘ₗ LinearMap.snd R R R else 0).codRestrict (deg R n)
      fun x => by
        rw [mem_deg]
        split_ifs with h h' <;> simp_all)

/-- The dual numbers are the direct sum of their parts of degree `0` and `-1`. -/
@[instance_reducible]
def decomposition (R : Type u) [CommRing R] : DirectSum.Decomposition (deg R) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun n => ↥(deg R n)) 0).comp (part 0).toAddMonoidHom +
      (DirectSum.of (fun n => ↥(deg R n)) (-1)).comp (part (-1)).toAddMonoidHom)
    (AddMonoidHom.ext fun x => by simp [part])
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rw [mem_deg] at hy
      by_cases h0 : i = 0
      · subst h0
        have h1 : part (-1) y = 0 := Subtype.ext (Prod.ext rfl (hy.2 (by decide)))
        have h2 : part 0 y = ⟨y, mem_deg.2 hy⟩ := Subtype.ext (Prod.ext rfl (hy.2 (by decide)).symm)
        simp [h1, h2]
      · by_cases h1 : i = -1
        · subst h1
          have h1 : part 0 y = 0 := Subtype.ext (Prod.ext (hy.1 (by decide)) rfl)
          have h2 : part (-1) y = ⟨y, mem_deg.2 hy⟩ :=
            Subtype.ext (Prod.ext (hy.1 (by decide)).symm rfl)
          simp [h1, h2]
        · obtain rfl : y = 0 := Prod.ext (hy.1 h0) (hy.2 h1)
          have h2 : (⟨0, mem_deg.2 hy⟩ : deg R i) = 0 := rfl
          simp [h2])

/-- The product adds degrees. -/
theorem mul_mem {p q : ℤ} {x y : R × R} (hx : x ∈ deg R p) (hy : y ∈ deg R q) :
    KoszulDG.mul x y ∈ deg R (p + q) := by
  rw [deg, neg_add]
  exact KoszulDG.mul_mem hx hy

variable (R)

/-- Scalars are in degree `0` and multiples of `ε` in degree `-1`; the differential is zero. -/
instance : ChainDGCategory R (LoweredDual R) where
  homDeg _ _ := deg R
  decomposition _ _ := decomposition R
  d _ _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  id_mem _ := KoszulDG.scalar_mem_deg 1
  comp_mem hf hg := mul_mem hf hg
  d_comp f _ hg := by
    simp only [LinearMap.zero_apply, Limits.comp_zero, Limits.zero_comp, smul_zero, add_zero]

/-- The product of morphisms is the product of the dual numbers, and the associator and the
braiding are identities. -/
instance : DGSymmetricMonoidalCategory R (LoweredDual R) where
  tensorObj _ _ := star R
  tensorHom := Linear.comp (S := R) (star R) (star R) (star R)
  tensorHom_mem hf hg := mul_mem hf hg
  d_tensorHom {_ _ _ _ _ f} g _ := by
    simp only [d, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
    exact (Limits.zero_comp (C := LoweredDual R) (Z := star R) (X := star R)).symm
  tensorHom_id _ _ := KoszulDG.mul_one _
  tensorHom_comp {_ _ _ _ _ _ p q _} f' g := fun hf hg' => by
    have h := KoszulDG.interchange f' g hf hg'
    rwa [neg_mul_neg] at h
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (LoweredDual R)).id_mem _
  associator_naturality := associator_naturality (C := KoszulDG (0 : R))
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (LoweredDual R)).id_mem _
  braiding_naturality hf hg := by
    have h := KoszulDG.comm_sign hf hg
    rwa [neg_mul_neg] at h
  pentagon := pentagon (C := KoszulDG (0 : R))
  hexagon := hexagon (C := KoszulDG (0 : R))
  symmetry := symmetry (C := KoszulDG (0 : R))

end LoweredDual

end CategoryTheory
