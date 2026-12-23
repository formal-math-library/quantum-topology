import Canon.CategoryTheory.Strict.AugmentedDirectedComplex.Involution
import Mathlib.Algebra.Group.Submonoid.Operations

open CategoryTheory

namespace AugmentedDirectedComplex

/-- The empty augmented directed complex `λ(∅)`: `0` in every degree, `ε = 0`, `B = 0`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.33.
Catalogue: ht-def-oriental. -/
def empty : AugmentedDirectedComplex where
  complex :=
    { X := fun _ => AddCommGrpCat.of PUnit
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.comp_zero }
  augmentation := 0
  d_comp_augmentation := Limits.comp_zero
  submonoid := fun _ => ⊥
  augmentation_nonneg := fun _ _ => show (0 : ℤ) ≤ 0 from le_rfl

variable (A : AugmentedDirectedComplex)

/-- The groups of `A ⋆ D⁰`: `A_0 ⊕ ℤv` in degree 0 (`v` the new vertex) and `A_{k+1} ⊕ A_k` in
degree `k + 1` (the cells `a` of `A` and their cones `a ⋆ v`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.33.
Catalogue: ht-def-oriental. -/
def coneX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of (A.complex.X 0 × ℤ)
  | k + 1 => AddCommGrpCat.of (A.complex.X (k + 1) × A.complex.X k)

/-- The differential of `A ⋆ D⁰`: `∂(a, c) = (∂a - c, ε(c))` from degree 1 and
`∂(a, c) = (∂a + (-1)^k c, ∂c)` from degree `k + 2`, where `(0, c)` is the cone `c ⋆ v`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.33.
Catalogue: ht-def-oriental. -/
def coneD : ∀ n, coneX A (n + 1) ⟶ coneX A n
  | 0 => AddCommGrpCat.ofHom
      (((A.complex.d 1 0).hom.comp (AddMonoidHom.fst (A.complex.X 1) (A.complex.X 0)) -
          AddMonoidHom.snd (A.complex.X 1) (A.complex.X 0)).prod
        (A.augmentation.hom.comp (AddMonoidHom.snd (A.complex.X 1) (A.complex.X 0))))
  | k + 1 => AddCommGrpCat.ofHom
      (((A.complex.d (k + 2) (k + 1)).hom.comp
            (AddMonoidHom.fst (A.complex.X (k + 2)) (A.complex.X (k + 1))) +
          (-1 : ℤ) ^ k • AddMonoidHom.snd (A.complex.X (k + 2)) (A.complex.X (k + 1))).prod
        ((A.complex.d (k + 1) k).hom.comp
          (AddMonoidHom.snd (A.complex.X (k + 2)) (A.complex.X (k + 1)))))

/-- The join `A ⋆ D⁰` of `A` with the point: groups `coneX`, differential `coneD`,
`ε(a, m) = ε(a) + m`, basis monoid `B_0 × ℕ` in degree 0 and `B_{k+1} × B_k` in degree `k + 1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.33.
Catalogue: ht-def-oriental. -/
def coneRight : AugmentedDirectedComplex where
  complex := ChainComplex.of (coneX A) (coneD A) fun n => by
    have dd : ∀ i j k (x : A.complex.X i), (A.complex.d j k).hom ((A.complex.d i j).hom x) = 0 :=
      fun i j k x => congrArg (fun f => f.hom x) (A.complex.d_comp_d i j k)
    have hε : ∀ x, A.augmentation.hom ((A.complex.d 1 0).hom x) = 0 :=
      fun x => congrArg (fun f => f.hom x) A.d_comp_augmentation
    refine AddCommGrpCat.ext fun x => ?_
    rcases n with _ | k
    · obtain ⟨a, c⟩ := x
      show (((A.complex.d 1 0).hom ((A.complex.d 2 1).hom a + (-1 : ℤ) ^ 0 • c) -
          (A.complex.d 1 0).hom c, A.augmentation.hom ((A.complex.d 1 0).hom c)) :
            A.complex.X 0 × ℤ) = (0, 0)
      rw [pow_zero, one_smul, map_add, dd, zero_add, sub_self, hε]
    · obtain ⟨a, c⟩ := x
      show (((A.complex.d (k + 2) (k + 1)).hom ((A.complex.d (k + 3) (k + 2)).hom a +
          (-1 : ℤ) ^ (k + 1) • c) + (-1 : ℤ) ^ k • (A.complex.d (k + 2) (k + 1)).hom c,
          (A.complex.d (k + 1) k).hom ((A.complex.d (k + 2) (k + 1)).hom c)) :
            A.complex.X (k + 1) × A.complex.X k) = (0, 0)
      rw [map_add, map_zsmul, dd, dd, zero_add, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  augmentation := AddCommGrpCat.ofHom
    (A.augmentation.hom.comp (AddMonoidHom.fst (A.complex.X 0) ℤ) + AddMonoidHom.snd _ ℤ)
  d_comp_augmentation := by
    refine AddCommGrpCat.ext fun x => ?_
    obtain ⟨a, c⟩ := x
    show A.augmentation.hom ((A.complex.d 1 0).hom a - c) + A.augmentation.hom c = 0
    rw [map_sub, sub_add_cancel]
    exact congrArg (fun f => f.hom a) A.d_comp_augmentation
  submonoid
    | 0 =>
      { carrier := {p : A.complex.X 0 × ℤ | p.1 ∈ A.submonoid 0 ∧ 0 ≤ p.2}
        add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, add_nonneg ha.2 hb.2⟩
        zero_mem' := ⟨zero_mem _, le_rfl⟩ }
    | k + 1 => (A.submonoid (k + 1)).prod (A.submonoid k)
  augmentation_nonneg := fun (x : A.complex.X 0 × ℤ) hx =>
    add_nonneg (A.augmentation_nonneg x.1 hx.1) hx.2

/-- The `n`-th oriental `Δ^n = ∅ ⋆ D⁰ ⋆ ⋯ ⋆ D⁰` (`n + 1` copies of the point), as the
augmented directed complex `λ(Δ^n)`: `Δ⁰ = ∅ ⋆ D⁰` and `Δ^(n+1) = Δ^n ⋆ D⁰`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.6.33.
Catalogue: ht-def-oriental. -/
def oriental : ℕ → AugmentedDirectedComplex
  | 0 => empty.coneRight
  | n + 1 => (oriental n).coneRight

/-- The `n`-th antioriental `(Δ^n)^co`: the `co` dual of the `n`-th oriental.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 3.7.10.
Catalogue: ht-def-the-n-th-antioriental. -/
def antioriental (n : ℕ) : AugmentedDirectedComplex := (oriental n).co

end AugmentedDirectedComplex
