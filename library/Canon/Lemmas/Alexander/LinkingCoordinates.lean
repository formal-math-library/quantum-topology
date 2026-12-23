/-
Change of coordinates for a homomorphism to a free abelian group of finite rank.
-/
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coordinates against a generating family

A homomorphism `ℓ` from an abelian group `H` to `ℤ^r` is thought of as giving, for every element
of `H`, its pairings with the elements of a basis `b` of a free abelian group `HF`.  Its pairings
with any other element of `HF` are then integer combinations of these.  If the pairings with two
families that together generate `HF` form a bijection from `H`, then `ℓ` is a bijection.

This is used for the linking numbers of the loops of the complement of a Seifert surface with
the curves of the surface: the surface comes with the basis of its Seifert matrix, while the
duality is proved for a family of curves adapted to the surface.
-/

namespace Alexander

/-- **Change of coordinates for a linking map.**  Let `b` be a basis of the free abelian group
`HF`, and let the families `x`, `d` together generate `HF`.  If the coordinates of a homomorphism
`ℓ : H → ℤ^r` against the elements `x i` and `d k`, computed through the coordinates of these
elements in the basis `b`, form a bijection from `H`, then `ℓ` itself is bijective. -/
theorem bijective_of_bijective_prod {H HF : Type*} [AddCommGroup H] [AddCommGroup HF]
    {r : ℕ} {ι κ : Type*} (b : Module.Basis (Fin r) ℤ HF) (ℓ : H →+ (Fin r → ℤ))
    (x : ι → HF) (d : κ → HF) (hgen : AddSubgroup.closure (Set.range x ∪ Set.range d) = ⊤)
    (ℓx : H →+ (ι → ℤ)) (ℓd : H →+ (κ → ℤ))
    (hx : ∀ h i, ℓx h i = ∑ j, b.repr (x i) j * ℓ h j)
    (hd : ∀ h k, ℓd h k = ∑ j, b.repr (d k) j * ℓ h j)
    (hbij : Function.Bijective fun h : H => (ℓx h, ℓd h)) : Function.Bijective ℓ := by
  constructor
  · intro h h' hh
    apply hbij.1
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · show ℓx h i = ℓx h' i
      rw [hx, hx, hh]
    · show ℓd h k = ℓd h' k
      rw [hd, hd, hh]
  · intro v
    obtain ⟨h, hh⟩ := hbij.2
      (fun i => ∑ j, b.repr (x i) j * v j, fun k => ∑ j, b.repr (d k) j * v j)
    refine ⟨h, ?_⟩
    have h1 : ∀ i, ∑ j, b.repr (x i) j * (ℓ h j - v j) = 0 := by
      intro i
      have e := congrFun (congrArg Prod.fst hh) i
      simp only [hx] at e
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e, sub_self]
    have h2 : ∀ k, ∑ j, b.repr (d k) j * (ℓ h j - v j) = 0 := by
      intro k
      have e := congrFun (congrArg Prod.snd hh) k
      simp only [hd] at e
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e, sub_self]
    -- the functional with coordinates `ℓ h - v` vanishes on generators
    let φ : HF →+ ℤ :=
      { toFun := fun z => ∑ j, b.repr z j * (ℓ h j - v j)
        map_zero' := by simp
        map_add' := fun z z' => by
          simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib] }
    have hφ : φ = 0 := by
      have hle : AddSubgroup.closure (Set.range x ∪ Set.range d) ≤ φ.ker := by
        rw [AddSubgroup.closure_le]
        rintro z (⟨i, rfl⟩ | ⟨k, rfl⟩)
        · exact h1 i
        · exact h2 k
      rw [hgen, top_le_iff] at hle
      exact (AddMonoidHom.ker_eq_top_iff).1 hle
    funext j
    have e : φ (b j) = ℓ h j - v j := by
      show ∑ j', b.repr (b j) j' * (ℓ h j' - v j') = ℓ h j - v j
      rw [b.repr_self, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [Finsupp.single_eq_of_ne hj']
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hφ, AddMonoidHom.zero_apply] at e
    exact (sub_eq_zero.1 e.symm)

end Alexander
